/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Control.LinearControllability
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace WantedExt.Analysis.LinearQuadraticInfiniteHorizonWanted

open Filter MeasureTheory Set
open scoped ENNReal Topology

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **The infinite-horizon linear-quadratic regulator.** For a controllable linear system
`ẋ = A x + B u` with self-adjoint cost operators `Q ≥ 0` and `R > 0`, the Riccati flow
from zero is globally defined on the nonnegative ray, increases in the quadratic-form
order, and converges to a self-adjoint positive semidefinite solution `P` of the algebraic
Riccati equation. From each initial state `x`, the least cost is `⟪x, P x⟫`. It is attained
by the feedback `u = -R⁻¹ B* P ξ`, where `ξ` is the corresponding state trajectory. Any
minimizing control agrees with the optimal control almost everywhere. If `Q > 0`, then
`P > 0` and every closed-loop trajectory tends to zero.

The cost is the nonnegative extended integral, so it may be infinite. Admissible states
are continuous and satisfy the integral equation with a locally integrable control.
The explicit two-sided inverse of `R` avoids a totalized inverse in the statement.

Source: Eduardo D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf),
2nd ed. (1998), §8.4, (8.53)–(8.55), pp. 380–381, Lemma 8.4.1, pp. 381–382, and
Theorem 41, p. 384. The admissible class here is locally integrable rather than locally
essentially bounded. For finite cost, positivity of `R` gives local square integrability,
allowing the finite-horizon lower bound to extend by truncation of the input. -/
public theorem_wanted continuous_lqr_infinite_horizon
    {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (Q : E →L[ℝ] E) (R Rinverse : U →L[ℝ] U)
    (hQ : Q.adjoint = Q) (hQnonneg : ∀ x, 0 ≤ ⟪x, Q x⟫)
    (hR : R.adjoint = R) (hRpos : ∀ u ≠ 0, 0 < ⟪u, R u⟫)
    (hRleft : Rinverse.comp R = ContinuousLinearMap.id ℝ U)
    (hRright : R.comp Rinverse = ContinuousLinearMap.id ℝ U)
    (hctrl : MathlibExt.Analysis.Control.IsControllableOn A B 1) :
    let riccatiField := fun P : E →L[ℝ] E =>
      -(P.comp (B.comp (Rinverse.comp (B.adjoint.comp P)))) + P.comp A + A.adjoint.comp P + Q
    let isRiccati := fun flow : ℝ → E →L[ℝ] E =>
      flow 0 = 0 ∧ ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt flow (riccatiField (flow t)) (Ici 0) t
    let admissible := fun (x : E) (u : ℝ → U) (ξ : ℝ → E) =>
      LocallyIntegrableOn u (Ici (0 : ℝ)) volume ∧ ContinuousOn ξ (Ici (0 : ℝ)) ∧
      ∀ t ∈ Ici (0 : ℝ), ξ t = x + ∫ s in (0 : ℝ)..t, A (ξ s) + B (u s)
    let cost := fun (u : ℝ → U) (ξ : ℝ → E) =>
      ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (⟪u t, R (u t)⟫ + ⟪ξ t, Q (ξ t)⟫) ∂volume
    ∃ (flow : ℝ → E →L[ℝ] E) (P : E →L[ℝ] E),
      isRiccati flow ∧
      (∀ other, isRiccati other → EqOn other flow (Ici (0 : ℝ))) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ x, ⟪x, flow s x⟫ ≤ ⟪x, flow t x⟫) ∧
      Tendsto flow atTop (𝓝 P) ∧ P.adjoint = P ∧ (∀ x, 0 ≤ ⟪x, P x⟫) ∧
      riccatiField P = 0 ∧
      let F := -(Rinverse.comp (B.adjoint.comp P))
      let closed := A + B.comp F
      (∀ x, IsLeast {z : ℝ≥0∞ | ∃ u ξ, admissible x u ξ ∧ cost u ξ = z}
          (ENNReal.ofReal ⟪x, P x⟫) ∧
        ∃ ξopt : ℝ → E,
          admissible x (F ∘ ξopt) ξopt ∧ cost (F ∘ ξopt) ξopt = ENNReal.ofReal ⟪x, P x⟫ ∧
          (∀ u ξ, admissible x u ξ → cost u ξ = ENNReal.ofReal ⟪x, P x⟫ →
            ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u t = F (ξopt t))) ∧
      ((∀ x ≠ 0, 0 < ⟪x, Q x⟫) →
        (∀ x ≠ 0, 0 < ⟪x, P x⟫) ∧
        ∀ ξ : ℝ → E, (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt ξ (closed (ξ t)) (Ici 0) t) →
          Tendsto ξ atTop (𝓝 0))

end WantedExt.Analysis.LinearQuadraticInfiniteHorizonWanted
