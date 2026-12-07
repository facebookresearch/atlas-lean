# Shifted partial derivative

For a polynomial `f` in `n` variables, this is the family
indexed by `{a : Fin n →₀ ℕ // a.degree = ℓ} × Sym (Fin n) k`: the pairs `(a, α)` of an exponent
`a` with `a.degree = ℓ`, so that the monomial `x^a` has degree exactly `ℓ`, and a multiset `α`
of exactly `k` variables. Its member at `(a, α)` is `x^a * ∂^α f`: the ordinary formal partial
derivatives `pderiv i` of `f` along the variables `i` of `α`, taken with multiplicity (their
order does not matter), times the monic monomial `x^a = monomial a 1`.
