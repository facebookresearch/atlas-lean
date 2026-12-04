# Finitely many separating linear forms give coordinates

On a vector space `V` of finite
dimension `r` over a field `K`, a family `ψ` of linear forms, indexed by a linearly ordered type,
such that only `0` is killed by all of them, contains `r` forms `ψ (n 1), …, ψ (n r)`, with
`n 1 < ⋯ < n r`, such that `v ↦ (ψ (n 1) v, …, ψ (n r) v)` is a bijection `V → K^r`: by
Mathlib's `Submodule.span_eq_top_of_ne_zero`, the `ψ i` span the dual, so `r` of them form a basis
of it.
