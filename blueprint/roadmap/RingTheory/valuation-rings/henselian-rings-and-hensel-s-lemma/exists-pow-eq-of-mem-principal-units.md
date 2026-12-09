# `p`-th roots of principal units

Let `B` be a complete discrete valuation ring with maximal
ideal `𝔪`, `p` a prime with `(p) = 𝔪 ^ e`, and `e < (p - 1) n`. Then every principal unit `z` of
level `n + e` is `u ^ p` for a principal unit `u` of level `n`.

With a uniformizer `π`, `p = π ^ e c` for a unit `c`, `z = 1 + π ^ (n + e) t`, and
`(1 + π ^ n w) ^ p - z = π ^ (n + e) g(w)` for a polynomial `g = c X + ∑_{j ≥ 2} b_j X ^ j - t`
whose coefficients `b_j` lie in `𝔪`; Hensel's lemma
(`Polynomial.exists_isRoot_sub_mem_maximalIdeal_of_isUnit_derivative`) gives a root of `g` near
`t / c`.
