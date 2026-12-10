# The Euler product of a twisted factor series, from bounds at primes

Let `D ≠ -1`,
`χ_D(n) = (D/n)` the Kronecker symbol, and `γ : ℕ →*₀ ℂ` completely multiplicative with
`|γ(p)| ≤ 1` at every prime `p`. Then the coefficients
`twistedFactorCoeff D γ = |μ| γ √· ⍟ χ_D γ √·`:
* are multiplicative;
* have the local power series `(1 + γ(p)√p X) ∑_k (χ_D(p) γ(p)√p)^k X^k` at every prime `p`;
* for `Re s > 3/2`, have an absolutely convergent L-series, equal to the Euler product
  `∏_p (1 + γ(p)√p p^{-s}) (1 - χ_D(p) γ(p)√p p^{-s})⁻¹`.
