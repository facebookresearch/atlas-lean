# Tie rule of the knapsack algorithm

Among all feasible selections of maximum value, the
returned selection comes first in the later-index exclusion priority: if it selects an item that
another optimal selection `T` does not, then `T` selects a later item that it does not. The
priority depends only on item indices, not on weights or values.
