/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ReactionDiffusionSICA

/-!
# Well-posedness and optimal space–time treatment of the reaction–diffusion SICA model

The results of Zine, El Adraoui and Torres on the treatment problem of
`Domains.Biology.Epidemiology.ReactionDiffusionSICA`: for every admissible treatment the
reaction–diffusion SICA system has a unique strong solution, which is nonnegative and bounded
independently of the treatment (Theorem 1); an optimal treatment exists (Theorem 2); the
control-to-state map has directional derivatives given by the linearized system (Theorem 3); and
the adjoint system has a unique solution, through which every optimal treatment is the projection
of `I* (p₂ - p₁) / b` onto `[0, 1]` (Lemma 4 and Theorem 5). The model, the solution notions, the
admissible treatments, the cost and the projection form of the pointwise variational inequality
(`variationalInequality_iff`) are defined and proved in the `Domains` module.

## References

* H. Zine, A. El Adraoui, D. F. M. Torres, "Mathematical analysis, forecasting and optimal
  control of HIV/AIDS spatiotemporal transmission with a reaction diffusion SICA model", AIMS
  Mathematics 7 (2022), 16519–16535, <https://doi.org/10.3934/math.2022904>. Results are numbered
  as in the arXiv version, <https://doi.org/10.48550/arXiv.2207.02527>: Theorems 1, 2, 3 and 5,
  Lemma 4, the cost (5.1), the adjoint system (6.1) and the formula (6.2).
-/

open MeasureTheory Set Function
open scoped ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
open Domains.Biology.Epidemiology.ReactionDiffusionSICA

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ReactionDiffusionSICAWanted

/-- **Optimal space–time treatment in the reaction–diffusion SICA model** (Zine, El Adraoui and
Torres, Theorems 1, 2, 3 and 5 and Lemma 4). Let `Ω ⊂ ℝ²` be a bounded domain with boundary of
class `C^{2,α}`, `α > 0` (`IsC2AlphaDomain`), `T > 0` and `Q = (0, T) × Ω`. Let the diffusion
coefficients `d_S, d_I, d_C, d_A` be positive and the other parameters nonnegative
(`Params.Hypotheses`), and let the initial data `z₀ = (S₀, I₀, C₀, A₀)` lie in the domain of the
diffusion operator, `z₀ᵢ ∈ H²(Ω)` with `∂_ν z₀ᵢ = 0` on `∂Ω` (`MemSobolevOn 2 2`,
`HasZeroNormalDerivOn`), and be nonnegative almost everywhere. States are strong solutions in
`W^{1,2}(0, T; L²(Ω)⁴)` with components in `L²(0, T; H²(Ω))` (`IsState`), and two states are the
same when they agree in `L²(Ω)` at every `t ∈ [0, T]`. Admissible treatments are
`U_ad = {u ∈ L²(Q) | 0 ≤ u ≤ 1}` (`admissibleControls`), and with weights `a, b > 0` the cost is
`J(z, u) = ∫_Q a I + (b / 2) ∫_Q u²` (`cost`).

1. **Well-posedness** (Theorem 1). Every `u ∈ U_ad` has a state, and it is unique. There is `C`
   such that for every `u ∈ U_ad`, every state `z` of `u` and every component `zᵢ`: `zᵢ(t) ≥ 0`
   almost everywhere on `Ω` for every `t ∈ [0, T]`, `zᵢ ∈ L^∞(0, T; H¹(Ω)) ∩ L^∞(Q)`, and
   `‖∂ₜzᵢ‖_{L²(Q)} + ‖zᵢ‖_{L²(0,T;H²(Ω))} + ‖zᵢ(t)‖_{H¹(Ω)} + ‖zᵢ‖_{L^∞(Q)} ≤ C` for every
   `t ∈ [0, T]` (`timeDerivNorm 0`, `lqSobolevNorm 2 2 2`, `sobolevNorm 1 2`).
2. **Existence of an optimal treatment** (Theorem 2). There is an optimal pair `(z*, u*)`
   (`IsOptimalPair`): `u* ∈ U_ad` with state `z*`, and `J(z*, u*) ≤ J(z, u)` for every `u ∈ U_ad`
   with state `z`.
3. **Sensitivities** (Theorem 3). Let `(z*, u*)` be an optimal pair and `v` a feasible direction,
   `u* + ε₀ v ∈ U_ad` for some `ε₀ > 0`. The linearized system
   `∂ₜZ = M Z + F(z*, u*) Z + v R(z*)`, `∂_ν Z = 0`, `Z(0) = 0` (`IsLinearizedState`, with the
   Jacobian `F` of the reaction terms, `Params.jacobian`, and `R(z*) = (I*, -I*, 0, 0)`,
   `controlDeriv`) has a solution `Z`, unique as above, and the control-to-state map is Gâteaux
   differentiable at `u*` in the direction `v` with derivative `Z`: for every state `z^ε` of
   `u* + ε v`, `‖(z^ε_i - z*_i) / ε - Z_i‖_{W^{1,2}(0,T;L²(Ω))} → 0` as `ε → 0⁺`, uniformly in
   the choice of `z^ε` (`w12Norm`).
4. **Optimality condition** (Lemma 4 and Theorem 5). For every optimal pair `(z*, u*)`, the
   adjoint system `-∂ₜp - M p - F(z*, u*)ᵀ p = (0, a, 0, 0)`, `∂_ν p = 0`, `p(T) = 0`
   (`IsAdjointState`) has a solution `p = (p₁, p₂, p₃, p₄)`, unique as above, and every solution
   gives `u* = min(1, max(0, I* (p₂ - p₁) / b))` almost everywhere on `Q`. In Lean the components
   are numbered from `0`: `I* = z 1`, `p₁ = p 0` and `p₂ = p 1`.

The source states Theorem 1 for nonnegative parameters; here the diffusion coefficients are
positive and the other parameters nonnegative. The source's Theorem 3 prints `F` without the
derivatives of `β Φ S` in `I`, `C`, `A` and of `± u I` in `I`, and `R` with the opposite sign;
`F` and `R` here are the derivatives of the reaction terms (`reaction_add`,
`reaction_add_control`). The upper bound `u_max` of the source's (6.2) is the bound `1` of `U_ad`,
and the norm of `u` in its (5.1) is that of `L²(Q)`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), 16519–16535;
arXiv:2207.02527, Section 3 (system (3.2)), Section 4 (the operator `A`, `D(A)`, (4.2) and
Theorem 1), Section 5 ((5.1) and Theorem 2) and Section 6 (Theorem 3, (6.1), Lemma 4, Theorem 5
and (6.2)). -/
public theorem_wanted wellPosed_and_optimalTreatment {α : ℝ≥0} (hα : 0 < α) {Ω : Set (E 2)}
    (hΩ : IsC2AlphaDomain α Ω) {P : Params} (hP : P.Hypotheses) {T : ℝ} (hT : 0 < T)
    {z₀ : Fin 4 → E 2 → ℝ}
    (hz₀ : ∀ i, MemSobolevOn 2 2 Ω (z₀ i) ∧ HasZeroNormalDerivOn Ω (z₀ i) ∧
      0 ≤ᵐ[volume.restrict Ω] z₀ i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -- 1. Well-posedness: unique states, nonnegative and bounded independently of the treatment.
    ((∀ u ∈ admissibleControls T Ω, (∃ z, IsState P Ω T u z₀ z) ∧
        ∀ z z', IsState P Ω T u z₀ z → IsState P Ω T u z₀ z' →
          ∀ i, ∀ t ∈ Icc 0 T, z i t =ᵐ[volume.restrict Ω] z' i t) ∧
      ∃ C : ℝ, ∀ u ∈ admissibleControls T Ω, ∀ z, IsState P Ω T u z₀ z → ∀ i,
        (∀ t ∈ Icc 0 T, 0 ≤ᵐ[volume.restrict Ω] z i t) ∧
        MemLqSobolev ∞ 1 2 T Ω (z i) ∧
        MemLp (uncurry (z i)) ∞ (volume.restrict (cylinder T Ω)) ∧
        ∀ t ∈ Icc 0 T, timeDerivNorm 0 T Ω (z i) + lqSobolevNorm 2 2 2 T Ω (z i) +
            sobolevNorm 1 2 Ω (z i t) + eLpNorm (uncurry (z i)) ∞ (volume.restrict (cylinder T Ω)) ≤
          ENNReal.ofReal C) ∧
    -- 2. Existence of an optimal treatment.
    (∃ u z, IsOptimalPair P Ω T z₀ a b u z) ∧
    -- 3. Sensitivities: Gâteaux derivatives of the control-to-state map at an optimal treatment.
    (∀ u z, IsOptimalPair P Ω T z₀ a b u z → ∀ v : ℝ → E 2 → ℝ,
      (∃ ε₀ > 0, u + ε₀ • v ∈ admissibleControls T Ω) →
      (∃ Z, IsLinearizedState P Ω T u z v Z) ∧
      (∀ Z Z', IsLinearizedState P Ω T u z v Z → IsLinearizedState P Ω T u z v Z' →
        ∀ i, ∀ t ∈ Icc 0 T, Z i t =ᵐ[volume.restrict Ω] Z' i t) ∧
      ∀ Z, IsLinearizedState P Ω T u z v Z → ∀ δ > 0, ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁,
        ∀ zε, IsState P Ω T (u + ε • v) z₀ zε → ∀ i,
          w12Norm T Ω (fun t x => (zε i t x - z i t x) / ε - Z i t x) < ENNReal.ofReal δ) ∧
    -- 4. The adjoint system and the optimality condition.
    ∀ u z, IsOptimalPair P Ω T z₀ a b u z →
      (∃ p, IsAdjointState P Ω T a u z p) ∧
      (∀ p p', IsAdjointState P Ω T a u z p → IsAdjointState P Ω T a u z p' →
        ∀ i, ∀ t ∈ Icc 0 T, p i t =ᵐ[volume.restrict Ω] p' i t) ∧
      ∀ p, IsAdjointState P Ω T a u z p →
        ∀ᵐ q ∂(volume.restrict (cylinder T Ω)),
          u q.1 q.2 = min 1 (max 0 (z 1 q.1 q.2 * (p 1 q.1 q.2 - p 0 q.1 q.2) / b))

end WantedExt.Biology.Epidemiology.ReactionDiffusionSICAWanted
