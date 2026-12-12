# Hamilton–Jacobi sufficient condition for oscillator synchronization noise filtering

For symmetric positive semidefinite `R`, every positive HJI level with nonnegative `C²`
storage `V`, `V(0) = 0`, bounds the expected error energy by the expected initial storage
plus `ρ²` times the extrinsic-input energy, for every admissible input and finite horizon.
Zero initial error removes the storage term. Positive definite `R` and zero input give
the integrated mean-square synchronization bound `E ∫₀ᵀ (eᵀ R e)⁺ dt ≤ E V(e(0))⁺` for every
horizon `T ≥ 0`, without asserting asymptotic convergence.
If certified levels exist, their infimum bounds the optimal zero-initial-error filtering level
from above; both sets are bounded below by zero because they contain only positive levels.

The admissible class is fixed before choosing a certificate. Its members solve the stacked SDE
`de = (b + H v) dt + σ dw` with the measurability, adaptedness, continuity and integrability
conditions of `IsErrorSolution`. The Wiener coordinates are independent standard Brownian motions,
adapted to the filtration, whose joint increments are independent of the common past filtration.
Nonnegative extended expectations allow unbounded storage.

For `N` cells of dimension `m` with `p` extrinsic inputs per cell, specialize `d = N*m`,
`q = N*p`, `k = N`, identifying
coordinates with cell/component pairs. Take `b = ℱ + (C ⊗ I_m)𝒢`,
`H = diag(h_i - h_s)`, and `σ = ℱ_W + (C ⊗ I_m)𝒢_W` as in the assumed stacked model.
This diffusion is an assumption and is not inferred from the per-cell Wiener equations.

## Remarks

The source's claims beyond the statement above. Chen and Hsu, Proposition 1: "If there exists a
positive function V(e) > 0 with V(0) > 0 solving the following HJI,
$e^{T} R e + \left(\frac{\partial V(e)}{\partial e}\right)^{T} \big(F(x, s) + (C \otimes I_m) G(x, s)\big) + \frac{1}{4\rho^2} \left(\frac{\partial V(e)}{\partial e}\right)^{T} H H^{T} \frac{\partial V(e)}{\partial e} +
\frac{1}{2} \big(F_W(x, s) + (C \otimes I_m) G_W(x, s)\big) \frac{\partial^2 V(e)}{\partial e^2} \big(F_W(x, s) + (C \otimes I_m) G_W(x, s)\big) < 0$ (16)
then the stochastic intrinsic noise can be tolerated (i.e. the synchronization of coupled
synthetic genetic networks cannot destroyed by intrinsic noise) and the influence of extrinsic
environmental molecular noise v(t) on the synchronization of the nonlinear stochastic coupled
synthetic oscillation systems in (8) is less than or equal to a prescribed filtering level ρ,
i.e., the inequality in (14) holds." On the level: "the noise-filtering ability ρ0 on v(t) for
the synchronized synthetic oscillators can be evaluated by solving the constrained optimization
in (17)", where (17) is "$\rho_0 = \min \rho$ subject to HJI in (16) with V(e) > 0".

## Sources

- B.-S. Chen and C.-Y. Hsu, "Robust synchronization control scheme of a population of nonlinear stochastic synthetic genetic oscillators under intrinsic and extrinsic molecular noise via quorum sensing", BMC Systems Biology 6, 136 (2012), Proposition 1 with Eqs. (14), (15) and (17), https://doi.org/10.1186/1752-0509-6-136.
