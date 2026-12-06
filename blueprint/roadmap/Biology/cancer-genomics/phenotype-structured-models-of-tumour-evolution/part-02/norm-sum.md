# Left-hand side of the energy estimate (2.14)

For a `RegularWeakSolution`, the sum of
the following quantities, with values in `ℝ≥0∞`:

* `‖φ‖_{L^∞(H¹)} + ‖φ‖_{L²(H³)} + ‖φ‖_{L^{sφ}((H¹)*)} + ‖∂ₜφ‖_{L^{sφ}((H¹)*)}`;
* `‖σ‖_{L^∞(L²)} + ‖σ‖_{L^{sσ}((W^{1,ℓ})*)} + ‖∂ₜσ‖_{L^{sσ}((W^{1,ℓ})*)} + ‖σ‖_{L²(H¹)}`;
* `‖μ‖_{L²(H¹)} + b^{1/2} ‖trσ‖_{L²(L²(∂Ω))} + ‖p‖_{L^{kp}(H¹)} + ‖p‖_{L^q(H²)}`;
* `K^{-1/2}` times the sum of `∑ᵢ ‖vᵢ‖_{L²(L²)}`, `∑ᵢ ‖vᵢ‖_{L^q(H¹)}`,
  `‖div (φ v)‖_{L^{sφ}((H¹)*)}` and `‖div (σ v)‖_{L^{sσ}((W^{1,ℓ})*)}`.

Intersection norms are sums, `W^{1,s}(0, T; X)` norms are `‖u‖_{L^s(X)} + ‖∂ₜu‖_{L^s(X)}`,
dual norms are `dualNorm`, and `div (φ v)`, `div (σ v)` are the functionals
`ζ ↦ -∫_Ω φ v · ∇ζ`, `ζ ↦ -∫_Ω σ v · ∇ζ` of the weak forms (2.12a) and (2.12c). The factors
`b^{1/2}` and `K^{-1/2}` are `ENNReal.ofReal (√b)` and `ENNReal.ofReal (1 / √K)`; the latter
is `0` at `K = 0`.

## Sources

- H. Garcke and K. F. Lam, arXiv:1608.08758v2, Theorem 2.1, (2.14).
