# Exact decomposition program for trails

Let `N` be a flow network on a finite node type
and let `k` be a natural number. The decomposition program with `k` copies of the reachability
constraints, binary traversal counts `xᵢ e ≤ 1`, weights `1 ≤ wᵢ` and flow equations
`∑ᵢ wᵢ * xᵢ e = N.f e` for `e ∈ N.E` (a nonlinear integer program, with the products of decision
variables kept) has a solution if and only if `N` has a flow decomposition into at most `k`
`s`-`t` trails.

## Sources

- F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Section 3.3, Lemmas 2 and 3.
