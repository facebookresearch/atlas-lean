# Spatial partial derivative of a space-time function

For `ψ : ℝ × ℝ³ → ℝ` and a
coordinate `i`, `spaceDeriv i ψ (t, x)` is the Fréchet derivative of `ψ` at `(t, x)` applied to
`(0, eᵢ)`, that is `∂ₓᵢψ(t, x)`; it is `0` where `ψ` is not differentiable.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 3, weak adjoint system (3.10) (the gradient `∇v`).
