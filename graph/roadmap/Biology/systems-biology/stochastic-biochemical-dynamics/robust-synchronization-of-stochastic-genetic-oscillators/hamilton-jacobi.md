# Hamilton Jacobi

The Hamilton–Jacobi inequality for a weight `R`, drift `b`, input matrix `H`, diffusion `σ` and
level `ρ`: for every time `t ≥ 0` and every error `e`, `eᵀ R e + DV(e) b(t, e) + tr(σ(t, e)ᵀ
D²V(e) σ(t, e))/2 + ∇V(e)ᵀ H(t, e) H(t, e)ᵀ ∇V(e)/(4ρ²) ≤ 0`, the last term read as `0` when `ρ
= 0`. The squared directional derivatives sum to `∇Vᵀ H Hᵀ ∇V`; both derivatives are computed
from `V` itself.
