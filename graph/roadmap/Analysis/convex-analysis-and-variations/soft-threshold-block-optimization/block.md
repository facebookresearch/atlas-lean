# Block

Select a maximizer for a finite real score and nonnegative budget `c`. Return zero for a
zero score or zero budget. Otherwise return the normalized score if it fits; if not, use the
normalized nonzero residual at a positive threshold when `c ≥ √m`, where `m` counts the maximal
absolute scores. Below that boundary allocate the budget equally on those coordinates with
matching signs. For negative `c` the returned zero is infeasible. Selection is noncomputable.
