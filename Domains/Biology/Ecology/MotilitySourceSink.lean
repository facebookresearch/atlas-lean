/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# Critical motility in a source–sink antibiotic landscape

V. Piskovsky and N. M. Oliveira reduce their staircase model of resistance evolution to two
compartments: bacteria divide only in the first (the source), die everywhere at rate `δ`, and
move between the two compartments at rate `ν`. The wild-type profile `(N₁, N₂)` obeys

`Ṅ₁ = r (1 - N₁/K) N₁ - (δ + ν) N₁ + ν N₂`,
`Ṅ₂ = -(δ + ν) N₂ + ν N₁`.

Besides extinction the system has the fixed point

`N₁* = K (1 - δ(δ + 2ν) / (r(δ + ν)))`,  `N₂* = ν N₁* / (ν + δ)`,

and in the regime `δ < r < 2δ` — a viable source in a landscape that is a sink on average —
the fixed point is positive exactly below the **critical motility**
`ν_c = δ(r - δ)/(2δ - r)`, where the two fixed points collide and exchange stability.

## Main definitions

* `Parameters`, `Hypotheses`: the rates `r, δ, ν` and the carrying capacity `K`, and the
  regime `δ < r < 2δ` with positive constants.
* `sourceDrift`, `sinkDrift`, `IsSolution`: the two-compartment dynamics.
* `criticalMotility`, `sourceFixedPoint`, `sinkFixedPoint`: `ν_c` and the coexistence fixed
  point.
* `originDeterminant`, `originTrace`: the determinant and the trace of the linearization at
  extinction, as the source's Supplementary equation (S35) gives them.

## Main results

* `criticalMotility_pos`: `ν_c > 0`.
* `isEquilibrium_origin` and `isEquilibrium_fixedPoint`: both are fixed points.
* `sourceFixedPoint_pos_iff`, `sourceFixedPoint_eq_zero_iff`: the coexistence fixed point is
  positive exactly for `ν < ν_c`, and collides with extinction at `ν = ν_c`.
* `originDeterminant_pos_iff` and `originTrace_neg`: extinction is linearly stable exactly for
  `ν > ν_c`.

The global attraction statements are in
`WantedExt.Biology.Ecology.MotilitySourceSinkWanted`.

## References

* V. Piskovsky and N. M. Oliveira, "Bacterial motility can govern the dynamics of antibiotic
  resistance evolution", *Nature Communications* 14 (2023), 5584,
  <https://doi.org/10.1038/s41467-023-41196-8>, equations (1), (2) and (4)–(6).
-/

open Set

@[expose] public section

namespace Domains.Biology.Ecology.MotilitySourceSink

/-- **Parameters of the source–sink reduction**: the division rate `r` in the source, the
death rate `δ`, the motility `ν` and the carrying capacity `K`.

Source: V. Piskovsky and N. M. Oliveira, *Nat. Commun.* 14 (2023), 5584, equations (1) and
(4). -/
structure Parameters where
  /-- Division rate in the source compartment. -/
  r : ℝ
  /-- Death rate. -/
  δ : ℝ
  /-- Motility: the rate of moving to the neighbouring compartment. -/
  ν : ℝ
  /-- Carrying capacity of a compartment. -/
  K : ℝ

namespace Parameters

variable (P : Parameters)

/-- **The drift of the source compartment**, `r(1 - N₁/K) N₁ - (δ + ν) N₁ + ν N₂`. -/
noncomputable def sourceDrift (N₁ N₂ : ℝ) : ℝ :=
  P.r * (1 - N₁ / P.K) * N₁ - (P.δ + P.ν) * N₁ + P.ν * N₂

/-- **The drift of the sink compartment**, `-(δ + ν) N₂ + ν N₁`. -/
def sinkDrift (N₁ N₂ : ℝ) : ℝ := -(P.δ + P.ν) * N₂ + P.ν * N₁

/-- **The critical motility** `ν_c = δ(r - δ)/(2δ - r)`.

Source: V. Piskovsky and N. M. Oliveira, *Nat. Commun.* 14 (2023), 5584, equation (6). -/
noncomputable def criticalMotility : ℝ := P.δ * (P.r - P.δ) / (2 * P.δ - P.r)

/-- **The source component of the coexistence fixed point**,
`N₁* = K(1 - δ(δ + 2ν)/(r(δ + ν)))`.

Source: V. Piskovsky and N. M. Oliveira, *Nat. Commun.* 14 (2023), 5584, equation (5). -/
noncomputable def sourceFixedPoint : ℝ :=
  P.K * (1 - P.δ * (P.δ + 2 * P.ν) / (P.r * (P.δ + P.ν)))

/-- **The sink component of the coexistence fixed point**, `N₂* = ν N₁*/(ν + δ)`.

Source: V. Piskovsky and N. M. Oliveira, *Nat. Commun.* 14 (2023), 5584, equation (5). -/
noncomputable def sinkFixedPoint : ℝ := P.ν / (P.ν + P.δ) * P.sourceFixedPoint

/-- **The determinant of the linearization at extinction**,
`det = δ(δ - r) + ν(2δ - r)`.

Source: V. Piskovsky and N. M. Oliveira, *Nat. Commun.* 14 (2023), 5584, Supplementary
Information, proof of Theorem 1, equation (S35) (the Jacobian of the system, with its trace
and determinant at the origin). -/
def originDeterminant : ℝ := P.δ * (P.δ - P.r) + P.ν * (2 * P.δ - P.r)

/-- **The trace of the linearization at extinction**, `tr = r - 2δ - 2ν`.

Source: V. Piskovsky and N. M. Oliveira, *Nat. Commun.* 14 (2023), 5584, Supplementary
Information, proof of Theorem 1, equation (S35) (the Jacobian of the system, with its trace
and determinant at the origin). -/
def originTrace : ℝ := P.r - 2 * P.δ - 2 * P.ν

end Parameters

/-- **A solution of the source–sink dynamics** on `[0, ∞)`.

Source: V. Piskovsky and N. M. Oliveira, *Nat. Commun.* 14 (2023), 5584, equation (4). -/
def IsSolution (P : Parameters) (N₁ N₂ : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt N₁ (P.sourceDrift (N₁ t) (N₂ t)) (Ici 0) t ∧
    HasDerivWithinAt N₂ (P.sinkDrift (N₁ t) (N₂ t)) (Ici 0) t

/-- **Extinction is a fixed point** of the source–sink dynamics. -/
theorem isEquilibrium_origin (P : Parameters) :
    P.sourceDrift 0 0 = 0 ∧ P.sinkDrift 0 0 = 0 := by
  constructor <;> simp [Parameters.sourceDrift, Parameters.sinkDrift]

/-- **The regime of the page**: positive rates and capacity, a viable source and a landscape
that is a sink on average, `δ < r < 2δ`.

Source: V. Piskovsky and N. M. Oliveira, *Nat. Commun.* 14 (2023), 5584, the hypothesis of
equation (6). -/
structure Hypotheses (P : Parameters) : Prop where
  /-- The death rate is positive. -/
  δ_pos : 0 < P.δ
  /-- The motility is nonnegative. -/
  ν_nonneg : 0 ≤ P.ν
  /-- The carrying capacity is positive. -/
  K_pos : 0 < P.K
  /-- The source is viable. -/
  δ_lt_r : P.δ < P.r
  /-- The landscape is a sink on average. -/
  r_lt_two_δ : P.r < 2 * P.δ

namespace Hypotheses

variable {P : Parameters} (hP : Hypotheses P)
include hP

theorem r_pos : 0 < P.r := lt_trans hP.δ_pos hP.δ_lt_r

theorem sum_pos : 0 < P.δ + P.ν := by linarith [hP.δ_pos, hP.ν_nonneg]

theorem two_δ_sub_r_pos : 0 < 2 * P.δ - P.r := by linarith [hP.r_lt_two_δ]

/-- **The critical motility is positive.**

Source: V. Piskovsky and N. M. Oliveira, *Nat. Commun.* 14 (2023), 5584, equation (6). -/
theorem criticalMotility_pos : 0 < P.criticalMotility := by
  have h1 : 0 < P.δ * (P.r - P.δ) := mul_pos hP.δ_pos (by linarith [hP.δ_lt_r])
  exact div_pos h1 hP.two_δ_sub_r_pos

/-- **The coexistence fixed point is a fixed point.** Substituting `N₂ = ν N₁/(ν + δ)` into
the source equation gives `r(1 - N₁/K) = δ(δ + 2ν)/(δ + ν)`, which `N₁*` solves.

Source: V. Piskovsky and N. M. Oliveira, *Nat. Commun.* 14 (2023), 5584, equation (5) and the
substitution behind it. -/
theorem isEquilibrium_fixedPoint :
    P.sourceDrift P.sourceFixedPoint P.sinkFixedPoint = 0 ∧
      P.sinkDrift P.sourceFixedPoint P.sinkFixedPoint = 0 := by
  have hr := hP.r_pos
  have hsum := hP.sum_pos
  have hK := hP.K_pos
  have hνδ : P.ν + P.δ ≠ 0 := by
    have : 0 < P.ν + P.δ := by linarith [hP.δ_pos, hP.ν_nonneg]
    exact ne_of_gt this
  constructor
  · simp only [Parameters.sourceDrift, Parameters.sourceFixedPoint, Parameters.sinkFixedPoint]
    field_simp
    ring
  · simp only [Parameters.sinkDrift, Parameters.sinkFixedPoint]
    field_simp
    ring

/-- **The coexistence fixed point is positive exactly below the critical motility.**

Source: V. Piskovsky and N. M. Oliveira, *Nat. Commun.* 14 (2023), 5584, equations (5) and
(6). -/
theorem sourceFixedPoint_pos_iff : 0 < P.sourceFixedPoint ↔ P.ν < P.criticalMotility := by
  have hr := hP.r_pos
  have hsum := hP.sum_pos
  have hK := hP.K_pos
  have hden : 0 < P.r * (P.δ + P.ν) := mul_pos hr hsum
  rw [Parameters.sourceFixedPoint, Parameters.criticalMotility]
  rw [mul_pos_iff_of_pos_left hK, sub_pos, div_lt_one hden, lt_div_iff₀ hP.two_δ_sub_r_pos]
  constructor <;> intro h <;> nlinarith [h]

/-- **At the critical motility the two fixed points collide.**

Source: V. Piskovsky and N. M. Oliveira, *Nat. Commun.* 14 (2023), 5584, equation (6) (the
transcritical bifurcation). -/
theorem sourceFixedPoint_eq_zero_iff : P.sourceFixedPoint = 0 ↔ P.ν = P.criticalMotility := by
  have hr := hP.r_pos
  have hsum := hP.sum_pos
  have hK := hP.K_pos
  have h2 := hP.two_δ_sub_r_pos
  have hden : P.r * (P.δ + P.ν) ≠ 0 := by positivity
  have key : P.ν = P.criticalMotility ↔
      P.ν * (2 * P.δ - P.r) = P.δ * (P.r - P.δ) := by
    rw [Parameters.criticalMotility, eq_div_iff (ne_of_gt h2)]
  rw [key, Parameters.sourceFixedPoint, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (ne_of_gt hK)
    · have h' : P.δ * (P.δ + 2 * P.ν) = P.r * (P.δ + P.ν) := by
        field_simp at h
        linarith [h]
      linear_combination h'
  · intro h
    right
    field_simp
    linear_combination -h

/-- **The trace of the linearization at extinction is negative**, because the landscape is a
sink on average. -/
theorem originTrace_neg : P.originTrace < 0 := by
  have := hP.ν_nonneg
  have := hP.r_lt_two_δ
  simp only [Parameters.originTrace]
  linarith

/-- **The determinant of the linearization at extinction is positive exactly above the
critical motility.** With `originTrace_neg`, extinction is linearly stable exactly for
`ν > ν_c`; the source's Supplementary Theorem 1 reads this as the exchange of stability at
`ν_c`.

Source: V. Piskovsky and N. M. Oliveira, *Nat. Commun.* 14 (2023), 5584, equation (6) and
Supplementary Information, Theorem 1 with equation (S35). -/
theorem originDeterminant_pos_iff : 0 < P.originDeterminant ↔ P.criticalMotility < P.ν := by
  rw [Parameters.originDeterminant, Parameters.criticalMotility,
    div_lt_iff₀ hP.two_δ_sub_r_pos]
  constructor <;> intro h <;> nlinarith [h]

end Hypotheses

end Domains.Biology.Ecology.MotilitySourceSink
