# Iterated parent in the `t`-dominator tree

`G.domT t u k` is `(G.tParent t)^[k] u`, the
`k`-fold iterate of `G.tParent t` at `u`, so `G.domT t u 0 = u`. When every vertex of `G`
reaches `t`, it encodes the source's `dom_t(u, k)`, the `k`-th ancestor of `u` in the
`t`-dominator tree; the value `t` of `G.tParent t` at vertices without an immediate
`t`-dominator stands for the source's convention that `dom_t(u, k)` defaults to `t`.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 2.
