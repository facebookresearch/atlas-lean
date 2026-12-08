# One chase step

**One chase step** for finite sets `F` of functional and `J` of join dependencies over a
finite input attribute type `A`, with linearly ordered variables. The output index type `O`
is unchanged by every step.

* fd rule: for `f ∈ F`, `a ∈ f.rhs` and rows `u, v` agreeing on `f.lhs` with `u a ≠ v a`,
  replace the larger of `u a, v a` by the smaller throughout the rows and the summary.
* jd rule: for `j ∈ J` and a free tuple `u` not in the tableau such that every scheme `X` of
  `j` has a row agreeing with `u` on `X`, add `u`, keeping the summary.
