# Models Potential

The potential `Ψ` drives the diffusion `dX = -∇Ψ(X) dt + √(2σ²) dW` and its Euler–Maruyama
simulation. `Ψ` is differentiable. The path `X` is measurable at each time and almost surely
continuous, and almost surely, for every `t ≥ 0`, the drift is integrable on `[0, t]` and
`X(t) = X(0) - ∫₀ᵗ ∇Ψ(X(s)) ds + √(2σ²) W(t)`, where the coordinates of `W` are independent
standard Brownian motions in the Euclidean orthonormal coordinate system, `W` is independent of
`X(0)`, and `X(0)` has law `observed 0`. On the interval from `tᵢ` to `tᵢ₊₁` the simulation starts
from `Yᵢ⁰` with law `observed i`, independent of independent standard Gaussians `Zᵢ⁰, Zᵢ¹, …`, and
takes `stepsᵢ` steps `Yᵢʳ⁺¹ = Yᵢʳ - Δtᵢ ∇Ψ(Yᵢʳ) + √(2σ²Δtᵢ) Zᵢʳ` with
`Δtᵢ = (tᵢ₊₁ - tᵢ) / stepsᵢ`; `predicted i` is the law of `Yᵢ^(stepsᵢ)`.
