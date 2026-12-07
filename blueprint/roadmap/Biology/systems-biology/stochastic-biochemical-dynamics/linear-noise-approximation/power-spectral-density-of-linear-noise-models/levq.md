# Levq

The denominator coefficient `q_α`: `qₙ = 1`; `q_α = (n − α)⁻¹ [Tr(J Q'_{α-1}) + Tr(J Q_α Jᵀ)]`
for `1 ≤ α < n`; `q₀ = n⁻¹ Tr(J Q₀ Jᵀ)` for `n ≥ 1`, the same trace identity with `Q'₋₁ = 0` as
Rawat and Martiniani take it; `q₀ = 1` when `n = 0`; and `q_α = 0` for `α > n`. Rawat and Martiniani
(Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for a linear time-invariant
system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of the Jacobian `A` of
negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the wanted theorem below
writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices.
