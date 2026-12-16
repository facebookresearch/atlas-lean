# Surgery $\operatorname{do}(X_k = a)$

**Surgery $\operatorname{do}(X_k = a)$** on a linear SEM: the `k`-th structural equation is
replaced by `X_k = a`, i.e. row `k` of `B` is replaced by zero and the `k`-th noise term by the
constant `a`; the other equations and noise terms are unchanged. The result is `(1 - B')⁻¹ e'` for
the modified matrix `B'` and noise `e'`, for any `B`, with the matrix inverse taken as `0` when
`1 - B'` is singular, as for `solve`; for strictly lower triangular `B` it is the unique solution of
the modified system (`eq_doSolve_iff`).
