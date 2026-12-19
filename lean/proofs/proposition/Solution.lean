import Target
import DF5C

theorem wishpool_solution : wishpool_target_prop := by
  intro n m p hm hn _ hp hc
  exact DF.least n m p hm hn hp hc
