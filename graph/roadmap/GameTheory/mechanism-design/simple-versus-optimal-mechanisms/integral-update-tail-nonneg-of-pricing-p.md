# Nonnegative upper tails from a pointwise decrease in potential

Let `1 < u' ≤ γ' < γ`, `R γ' = R γ + D`, `1 ≤ φu ≤ u'`, and `0 < Fu ≤ 1`.
Assume `Ψ(u', Fu) ≤ D`, where `Ψ(p, f) = log (1 + p (1 - f) / f)` (`pricingPotential_eq_log`).
Let the real functions `Dk` and `Dk'` be integrable on `(1, γ]`. Suppose `Dk` is nondecreasing
on `[φu, γ]`, `Dk' ≤ 1` on `(φu, γ)`, and `∫_{φu}^γ (1 - Dk(x)) dx ≤ (u' - φu)(1 - Fu)`.

For each `y ∈ [1, φu)`, suppose there are `1 < p ≤ γ'`, `y ≤ φ' ≤ γ`, and values `F, F'` with
`0 < F ≤ 1`, `0 < F' ≤ 1`, and a potential decrease `Ψ(p, F') = Ψ(p, F) - D`.
Assume the following four bounds at those values:

* `(γ - y) - (p - y)(1 - F) ≤ ∫_y^γ Dk(x) dx`;
* `Dk'(x) ≤ F'` for `y < x < φ'`;
* `∫_{φ'}^γ Dk'(x) dx ≤ (γ - φ') - (p - φ')(1 - F')`;
* `(p - 1)(F' - F)/(exp (Q γ' - Q γ) - 1) ≤ γ - (F + p(1 - F))`, the nonnegativity of the
  left side of the paper's inequality (8), as used in its (42), not the positive margin of (8).

Then, for each `y ∈ [1, γ]`, `0 ≤ ∫_y^γ (Dk(x) exp (-Q γ) - Dk'(x) exp (-Q γ')) dx`. In the
paper `F` and `F'` are the values `F_k(p)` and `F̄_k(p)` of the buyer's value CDFs, and the
potential decrease is its update rule (3), `Ψ(p, F̄_k(p)) = Ψ(p, F_k(p)) - Δ_k` for
`0 < p ≤ ū_k`. Lemma 21 integrates the virtual-value CDFs `D_k` and `D̄_k`; the pointwise
bounds above constrain those CDFs but are not the potential update.

In §5.5, Lemma 21, Jin, Lu, Qi, Tang and Xiao show that for the pre- and post-update
virtual-value CDFs `D_k` and `D̄_k` of buyer `k`,
`∫_p^{γ_k} D_k(x) e^{-Q(γ_k)} dx ≥ ∫_p^{γ_k} D̄_k(x) e^{-Q(γ̄_k)} dx` for every `p ∈ [1, γ_k]`;
both integrals run to the pre-update threshold `γ_k`. Their proof is in Appendix I of
arXiv:1811.00763v1. This theorem assumes the estimates that proof uses instead of deriving
them from distributions.
