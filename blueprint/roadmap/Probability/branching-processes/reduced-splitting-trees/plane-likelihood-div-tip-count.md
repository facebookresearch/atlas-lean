# Plane Likelihood div tip Count

For real `q ≠ 0`, any real `a`, any `f : ℝ → ℝ` and any real tuple `x` of length `k`,
`(q · ∏_{i<k} f(xᵢ)) / (q · a^k) = ∏_{i<k} (f(xᵢ) / a)`. This algebraic identity uses
total division; it does not assume `a ≠ 0` or assert a probability law.

For i.i.d. depths of law `ν`, take `q = P(H>T)` and `a = P(H≤T)`. Suppose `f` is a density
of the entire retained measure: `∫_{A ∩ (0,T)} f(x) dx = ν.real(A ∩ (−∞,T])` for every
measurable `A`. If `q · a^k > 0`, conditioning on exactly `k` retained depths divides their
joint rectangle mass by `q · a^k`. The conditional density on `(0,T)^k` is then the product
on the right, including the empty product `1` for `k = 0`. There is no conditional-density
claim for a zero-mass count or for a retained atom missed by `f`.

## Sources

- A. Lambert, *The genealogy of a sample from a binary branching process*, arXiv:1710.02220v1, p. 5, equation (1) (oriented likelihood); rectangle and normalization identities here.
