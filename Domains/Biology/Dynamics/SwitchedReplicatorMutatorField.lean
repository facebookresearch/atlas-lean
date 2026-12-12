/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import MathlibExt.Analysis.ODE.ScalarAutonomous
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-type replicator–mutator field and its fixed points

For two types with coordination payoffs `b₁₁ = b₂₂ = 1`, `b₁₂ = b₁` and `b₂₁ = b₂`, and a mutation
rate `μ`, the type-1 frequency `x` follows `x' = Y_μ(x)` for the replicator–mutator field
`Y_μ(x) = x (b₁ + x (1 - b₁)) (1 - μ - x) + (1 - x) (1 + x (b₂ - 1)) (μ - x)` (`field`).

The switched dynamic of `Domains.Biology.Dynamics.SwitchedReplicatorMutator` alternates two
rates `μ₁ < μ₂`. `IsFixedPointConfig` records its hypotheses: the payoffs are in `[0, 1)`, the
rates in `[0, 1]`, the zeros of `Y_{μ₁}` in `[0, 1]` are exactly `a₁ < a₂ < a₃`, and the only zero
of `Y_{μ₂}` in `[0, 1]` is `â`.

## Main results

* `IsFixedPointConfig.order`: in this configuration `a₁ < â < a₂` when `b₁ < b₂`,
  `a₂ < â < a₃` when `b₂ < b₁`, and `â = a₂ = 1/2` when `b₁ = b₂`.
* `flow`: the flow of `Y_μ` on `[0, 1]` for `μ ∈ [0, 1]`, which moves monotonically towards a
  zero of the field (`flow_monotoneOn`, `flow_antitoneOn`).

## References

* A. Y. Vlasic, "Markovian Switching of Mutation Rates in Evolutionary Network Dynamics",
  International Game Theory Review 23(3) (2021) 2150001,
  https://doi.org/10.1142/S0219198921500018; numbering of arXiv:2005.00900v1 (the version read).
-/

@[expose] public section

open Set Filter Topology

namespace Domains.Biology.Dynamics.SwitchedReplicatorMutator

/-! ### The field -/

/-- **Two-type replicator–mutator field.** With coordination payoffs `b₁₁ = b₂₂ = 1`, `b₁₂ = b₁` and
`b₂₁ = b₂`, and mutation rate `μ`, the field at the type-1 frequency `x` is
`Y_μ(x) = x (b₁ + x (1 - b₁)) (1 - μ - x) + (1 - x) (1 + x (b₂ - 1)) (μ - x)`, for all real
arguments.

Source: introduced here, for the two-type replicator–mutator dynamic of A. Y. Vlasic, "Markovian
Switching of Mutation Rates in Evolutionary Network Dynamics", International Game Theory Review
23(3) (2021) 2150001, https://doi.org/10.1142/S0219198921500018; numbering of arXiv:2005.00900v1
(the version read), Section 2.1, which is stated there for payoffs in `[0, 1)`, `μ ∈ [0, 1]` and
`x ∈ [0, 1]`. -/
def field (b₁ b₂ μ x : ℝ) : ℝ :=
  x * (b₁ + x * (1 - b₁)) * (1 - μ - x) + (1 - x) * (1 + x * (b₂ - 1)) * (μ - x)

-- The mutation part `m(x) = (1 - x)(1 + x(b₂ - 1)) - x(b₁ + x(1 - b₁))` of the field:
-- `Y_μ = Y_0 + μ m`.
private def mutationTerm (b₁ b₂ x : ℝ) : ℝ := (1 - x) * (1 + x * (b₂ - 1)) - x * (b₁ + x * (1 - b₁))

variable {b₁ b₂ μ μ₁ μ₂ a₁ a₂ a₃ â x : ℝ}

private theorem field_eq_add (b₁ b₂ μ x : ℝ) :
    field b₁ b₂ μ x = field b₁ b₂ 0 x + μ * mutationTerm b₁ b₂ x := by
  unfold field mutationTerm; ring

private theorem field_zero_left (b₁ b₂ x : ℝ) :
    field b₁ b₂ 0 x = -(x * (1 - x) * ((1 - b₁) - (2 - b₁ - b₂) * x)) := by
  unfold field; ring

private theorem field_at_zero (b₁ b₂ μ : ℝ) : field b₁ b₂ μ 0 = μ := by unfold field; ring

private theorem field_at_one (b₁ b₂ μ : ℝ) : field b₁ b₂ μ 1 = -μ := by unfold field; ring

private theorem field_one_sub (b₁ b₂ μ x : ℝ) : field b₂ b₁ μ (1 - x) = -field b₁ b₂ μ x := by
  unfold field; ring

private theorem field_half (b₁ b₂ μ : ℝ) : field b₁ b₂ μ (1 / 2) = (b₂ - b₁) * (2 * μ - 1) / 8 := by
  unfold field; ring

private theorem field_eq_cubic (b₁ b₂ μ x : ℝ) :
    field b₁ b₂ μ x = (b₁ + b₂ - 2) * x ^ 3 + (3 - 2 * b₁ - b₂ + μ * (b₁ - b₂)) * x ^ 2 +
      (b₁ - 1 + μ * (b₂ - b₁ - 2)) * x + μ := by
  unfold field; ring

-- The field is the type-1 coordinate of the replicator–mutator field at `(x, 1 - x)`, with the
-- fitness `B y` of the payoff matrix `B = [[1, b₁], [b₂, 1]]` and the mutation matrix
-- `[[1 - μ, μ], [μ, 1 - μ]]`.
theorem field_eq_replicatorMutatorField (b₁ b₂ μ x : ℝ) :
    field b₁ b₂ μ x = ReplicatorMutatorSocialDilemma.replicatorMutatorField
      (fun y => Matrix.mulVec !![1, b₁; b₂, 1] y) !![1 - μ, μ; μ, 1 - μ] ![x, 1 - x] 0 := by
  simp [ReplicatorMutatorSocialDilemma.replicatorMutatorField,
    MathlibExt.Biology.Dynamics.Replicator.meanFitness, Fin.sum_univ_two, Matrix.mulVec,
    dotProduct, field]
  ring

-- The field is continuous in the frequency.
theorem continuous_field (b₁ b₂ μ : ℝ) : Continuous (field b₁ b₂ μ) := by
  unfold field; fun_prop

private theorem contDiff_field (b₁ b₂ μ : ℝ) : ContDiff ℝ 1 (field b₁ b₂ μ) := by
  unfold field; fun_prop

private theorem locallyLipschitz_field (b₁ b₂ μ : ℝ) : LocallyLipschitz (field b₁ b₂ μ) :=
  (contDiff_field b₁ b₂ μ).locallyLipschitz

private theorem continuous_mutationTerm (b₁ b₂ : ℝ) : Continuous (mutationTerm b₁ b₂) := by
  unfold mutationTerm; fun_prop

/-! ### The fixed-point configuration -/

/-- **Fixed-point configuration of the switched dynamic.** The payoffs `b₁, b₂` are in `[0, 1)`, the
mutation rates satisfy `0 ≤ μ₁ < μ₂ ≤ 1`, the zeros of `Y_{μ₁}` (`field`) in `[0, 1]` are exactly
`a₁ < a₂ < a₃`, and the only zero of `Y_{μ₂}` in `[0, 1]` is `â`.

Source: introduced here, for the fixed points of A. Y. Vlasic, "Markovian Switching of Mutation
Rates in Evolutionary Network Dynamics", International Game Theory Review 23(3) (2021) 2150001,
https://doi.org/10.1142/S0219198921500018; numbering of arXiv:2005.00900v1 (the version read),
Sections 2.1 and 2.2, which are stated there for `μ₁ < μ_c < μ₂`, with `μ_c` the critical rate of
the bifurcation of the two-type replicator–mutator dynamic: three fixed points `a₁ < a₂ < a₃` below
`μ_c` and one fixed point `â` above it. -/
structure IsFixedPointConfig (b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â : ℝ) : Prop where
  b₁_nonneg : 0 ≤ b₁
  b₁_lt_one : b₁ < 1
  b₂_nonneg : 0 ≤ b₂
  b₂_lt_one : b₂ < 1
  μ₁_nonneg : 0 ≤ μ₁
  μ₁_lt_μ₂ : μ₁ < μ₂
  μ₂_le_one : μ₂ ≤ 1
  a₁_nonneg : 0 ≤ a₁
  a₁_lt_a₂ : a₁ < a₂
  a₂_lt_a₃ : a₂ < a₃
  a₃_le_one : a₃ ≤ 1
  field_μ₁_eq_zero_iff : ∀ x ∈ Icc (0 : ℝ) 1, field b₁ b₂ μ₁ x = 0 ↔ x = a₁ ∨ x = a₂ ∨ x = a₃
  hat_mem : â ∈ Icc (0 : ℝ) 1
  field_μ₂_eq_zero_iff : ∀ x ∈ Icc (0 : ℝ) 1, field b₁ b₂ μ₂ x = 0 ↔ x = â

namespace IsFixedPointConfig

variable (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â)
include h

-- The rate above the critical one is positive.
theorem μ₂_pos : 0 < μ₂ := h.μ₁_nonneg.trans_lt h.μ₁_lt_μ₂

-- The lowest fixed point is in `[0, 1]`.
theorem a₁_mem : a₁ ∈ Icc (0 : ℝ) 1 :=
  ⟨h.a₁_nonneg, by linarith [h.a₁_lt_a₂, h.a₂_lt_a₃, h.a₃_le_one]⟩

-- The middle fixed point is in `[0, 1]`.
theorem a₂_mem : a₂ ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [h.a₁_nonneg, h.a₁_lt_a₂], by linarith [h.a₂_lt_a₃, h.a₃_le_one]⟩

private theorem a₃_mem : a₃ ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [h.a₁_nonneg, h.a₁_lt_a₂, h.a₂_lt_a₃], h.a₃_le_one⟩

-- The field below the critical rate vanishes at `a₁`.
theorem field_a₁ : field b₁ b₂ μ₁ a₁ = 0 := (h.field_μ₁_eq_zero_iff a₁ h.a₁_mem).2 (Or.inl rfl)

-- The field below the critical rate vanishes at `a₂`.
theorem field_a₂ : field b₁ b₂ μ₁ a₂ = 0 :=
  (h.field_μ₁_eq_zero_iff a₂ h.a₂_mem).2 (Or.inr (Or.inl rfl))

-- The field below the critical rate vanishes at `a₃`.
theorem field_a₃ : field b₁ b₂ μ₁ a₃ = 0 :=
  (h.field_μ₁_eq_zero_iff a₃ h.a₃_mem).2 (Or.inr (Or.inr rfl))

-- The field above the critical rate vanishes at `â`.
theorem field_hat : field b₁ b₂ μ₂ â = 0 := (h.field_μ₂_eq_zero_iff â h.hat_mem).2 rfl

-- The field below the critical rate factors through its three zeros.
private theorem field_μ₁_eq (x : ℝ) :
    field b₁ b₂ μ₁ x = (b₁ + b₂ - 2) * (x - a₁) * (x - a₂) * (x - a₃) := by
  set c := b₁ + b₂ - 2
  set α := (3 - 2 * b₁ - b₂ + μ₁ * (b₁ - b₂)) + c * (a₁ + a₂ + a₃)
  set β := (b₁ - 1 + μ₁ * (b₂ - b₁ - 2)) - c * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃)
  set γ := μ₁ + c * (a₁ * a₂ * a₃)
  have key : ∀ y, field b₁ b₂ μ₁ y =
      c * (y - a₁) * (y - a₂) * (y - a₃) + (α * y ^ 2 + β * y + γ) :=
    fun y => by rw [field_eq_cubic]; ring
  have e1 : α * a₁ ^ 2 + β * a₁ + γ = 0 := by have := key a₁; rw [h.field_a₁] at this; linarith
  have e2 : α * a₂ ^ 2 + β * a₂ + γ = 0 := by have := key a₂; rw [h.field_a₂] at this; linarith
  have e3 : α * a₃ ^ 2 + β * a₃ + γ = 0 := by have := key a₃; rw [h.field_a₃] at this; linarith
  have k12 : α * (a₁ + a₂) + β = 0 := by
    have : (a₁ - a₂) * (α * (a₁ + a₂) + β) = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h.a₁_lt_a₂.ne)
  have k23 : α * (a₂ + a₃) + β = 0 := by
    have : (a₂ - a₃) * (α * (a₂ + a₃) + β) = 0 := by linear_combination e2 - e3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h.a₂_lt_a₃.ne)
  have hα : α = 0 := by
    have : (a₁ - a₃) * α = 0 := by linear_combination k12 - k23
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (h.a₁_lt_a₂.trans h.a₂_lt_a₃).ne)
  have hβ : β = 0 := by linear_combination k12 - (a₁ + a₂) * hα
  have hγ : γ = 0 := by linear_combination e1 - a₁ ^ 2 * hα - a₁ * hβ
  rw [key, hα, hβ, hγ]
  ring

private theorem coeff_neg : b₁ + b₂ - 2 < 0 := by linarith [h.b₁_lt_one, h.b₂_lt_one]

-- Below the critical rate the field is positive below `a₁`.
theorem field_μ₁_pos_of_lt_a₁ (hx : x < a₁) : 0 < field b₁ b₂ μ₁ x := by
  rw [h.field_μ₁_eq]
  have h1 : x - a₁ < 0 := by linarith
  have h2 : x - a₂ < 0 := by linarith [h.a₁_lt_a₂]
  have h3 : x - a₃ < 0 := by linarith [h.a₁_lt_a₂, h.a₂_lt_a₃]
  have := h.coeff_neg
  have h12 : 0 < (x - a₁) * (x - a₂) := mul_pos_of_neg_of_neg h1 h2
  have : 0 < (b₁ + b₂ - 2) * (x - a₃) := mul_pos_of_neg_of_neg this h3
  nlinarith

-- Below the critical rate the field is negative on `(a₁, a₂)`.
theorem field_μ₁_neg_of_mem_Ioo₁₂ (hx₁ : a₁ < x) (hx₂ : x < a₂) : field b₁ b₂ μ₁ x < 0 := by
  rw [h.field_μ₁_eq]
  have h1 : 0 < x - a₁ := by linarith
  have h2 : x - a₂ < 0 := by linarith
  have h3 : x - a₃ < 0 := by linarith [h.a₂_lt_a₃]
  have := h.coeff_neg
  have h12 : (x - a₁) * (x - a₂) < 0 := mul_neg_of_pos_of_neg h1 h2
  have : 0 < (b₁ + b₂ - 2) * (x - a₃) := mul_pos_of_neg_of_neg this h3
  nlinarith

-- Below the critical rate the field is positive on `(a₂, a₃)`.
theorem field_μ₁_pos_of_mem_Ioo₂₃ (hx₂ : a₂ < x) (hx₃ : x < a₃) : 0 < field b₁ b₂ μ₁ x := by
  rw [h.field_μ₁_eq]
  have h1 : 0 < x - a₁ := by linarith [h.a₁_lt_a₂]
  have h2 : 0 < x - a₂ := by linarith
  have h3 : x - a₃ < 0 := by linarith
  have := h.coeff_neg
  have h12 : 0 < (x - a₁) * (x - a₂) := mul_pos h1 h2
  have : 0 < (b₁ + b₂ - 2) * (x - a₃) := mul_pos_of_neg_of_neg this h3
  nlinarith

-- Below the critical rate the field is negative above `a₃`.
theorem field_μ₁_neg_of_a₃_lt (hx : a₃ < x) : field b₁ b₂ μ₁ x < 0 := by
  rw [h.field_μ₁_eq]
  have h1 : 0 < x - a₁ := by linarith [h.a₁_lt_a₂, h.a₂_lt_a₃]
  have h2 : 0 < x - a₂ := by linarith [h.a₂_lt_a₃]
  have h3 : 0 < x - a₃ := by linarith
  have := h.coeff_neg
  have h12 : 0 < (x - a₁) * (x - a₂) := mul_pos h1 h2
  have : (b₁ + b₂ - 2) * (x - a₃) < 0 := mul_neg_of_neg_of_pos this h3
  nlinarith

-- Above the critical rate the field is positive on `[0, â)`.
theorem field_μ₂_pos_of_lt_hat (hx0 : 0 ≤ x) (hx : x < â) : 0 < field b₁ b₂ μ₂ x := by
  by_contra hle
  push Not at hle
  have hcont := (continuous_field b₁ b₂ μ₂).continuousOn (s := Icc 0 x)
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hx0 hcont
    ⟨hle, by rw [field_at_zero]; exact h.μ₂_pos.le⟩
  have hz1 : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.trans (hx.le.trans h.hat_mem.2)⟩
  have := (h.field_μ₂_eq_zero_iff z hz1).1 hz0
  linarith [hz.2]

-- Above the critical rate the field is negative on `(â, 1]`.
theorem field_μ₂_neg_of_hat_lt (hx : â < x) (hx1 : x ≤ 1) : field b₁ b₂ μ₂ x < 0 := by
  by_contra hle
  push Not at hle
  have hcont := (continuous_field b₁ b₂ μ₂).continuousOn (s := Icc x 1)
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hx1 hcont
    ⟨by rw [field_at_one]; linarith [h.μ₂_pos], hle⟩
  have hz1 : z ∈ Icc (0 : ℝ) 1 := ⟨(h.hat_mem.1.trans hx.le).trans hz.1, hz.2⟩
  have := (h.field_μ₂_eq_zero_iff z hz1).1 hz0
  linarith [hz.1]

-- The fixed point above the critical rate is positive.
theorem hat_pos : 0 < â := by
  rcases h.hat_mem.1.lt_or_eq with h0 | h0
  · exact h0
  · have := h.field_hat
    rw [← h0, field_at_zero] at this
    exact absurd this h.μ₂_pos.ne'

-- The fixed point above the critical rate is below `1`.
theorem hat_lt_one : â < 1 := by
  rcases h.hat_mem.2.lt_or_eq with h1 | h1
  · exact h1
  · have := h.field_hat
    rw [h1, field_at_one] at this
    linarith [h.μ₂_pos]

-- The **mirror configuration**: exchanging the two types, `x ↦ 1 - x` and `b₁ ↔ b₂`.
theorem mirror : IsFixedPointConfig b₂ b₁ μ₁ μ₂ (1 - a₃) (1 - a₂) (1 - a₁) (1 - â) where
  b₁_nonneg := h.b₂_nonneg
  b₁_lt_one := h.b₂_lt_one
  b₂_nonneg := h.b₁_nonneg
  b₂_lt_one := h.b₁_lt_one
  μ₁_nonneg := h.μ₁_nonneg
  μ₁_lt_μ₂ := h.μ₁_lt_μ₂
  μ₂_le_one := h.μ₂_le_one
  a₁_nonneg := by linarith [h.a₃_le_one]
  a₁_lt_a₂ := by linarith [h.a₂_lt_a₃]
  a₂_lt_a₃ := by linarith [h.a₁_lt_a₂]
  a₃_le_one := by linarith [h.a₁_nonneg]
  field_μ₁_eq_zero_iff := by
    intro y hy
    have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have e : field b₂ b₁ μ₁ y = -field b₁ b₂ μ₁ (1 - y) := by
      rw [← field_one_sub b₁ b₂ μ₁ (1 - y), sub_sub_cancel]
    rw [e, neg_eq_zero, h.field_μ₁_eq_zero_iff (1 - y) hy']
    constructor
    · rintro (e | e | e)
      · right; right; linarith
      · right; left; linarith
      · left; linarith
    · rintro (e | e | e)
      · right; right; linarith
      · right; left; linarith
      · left; linarith
  hat_mem := ⟨by linarith [h.hat_mem.2], by linarith [h.hat_mem.1]⟩
  field_μ₂_eq_zero_iff := by
    intro y hy
    have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have e : field b₂ b₁ μ₂ y = -field b₁ b₂ μ₂ (1 - y) := by
      rw [← field_one_sub b₁ b₂ μ₂ (1 - y), sub_sub_cancel]
    rw [e, neg_eq_zero, h.field_μ₂_eq_zero_iff (1 - y) hy']
    constructor <;> intro e <;> linarith

end IsFixedPointConfig

/-! ### The order of the fixed points -/

-- The numerator `N(x) = x (1 - x) ((1 - b₁) - (2 - b₁ - b₂) x)` of `-Y_0`.
private def numer (b₁ b₂ x : ℝ) : ℝ := x * (1 - x) * ((1 - b₁) - (2 - b₁ - b₂) * x)

private theorem field_eq_numer (b₁ b₂ μ x : ℝ) :
    field b₁ b₂ μ x = -numer b₁ b₂ x + μ * mutationTerm b₁ b₂ x := by
  unfold field numer mutationTerm; ring

private theorem mutationTerm_eq (b₁ b₂ x : ℝ) :
    mutationTerm b₁ b₂ x = 1 - (2 - (b₂ - b₁)) * x - (b₂ - b₁) * x ^ 2 := by
  unfold mutationTerm; ring

private theorem mutationTerm_lt_of_lt (hd0 : 0 ≤ b₂ - b₁) (hd1 : b₂ - b₁ < 1) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) : mutationTerm b₁ b₂ y < mutationTerm b₁ b₂ x := by
  rw [mutationTerm_eq, mutationTerm_eq]
  have : 0 < (y - x) * ((2 - (b₂ - b₁)) + (b₂ - b₁) * (x + y)) := by
    apply mul_pos (by linarith)
    nlinarith
  nlinarith

-- The derivative of `N / m`, written as a sum of terms that are positive below the zero of `m`.
private theorem numer_deriv_pos {d : ℝ} (hb₁ : 0 ≤ b₁) (hb₁' : b₁ < 1) (hd : 0 < d)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hm : 0 < 1 - (2 - d) * x - d * x ^ 2) :
    0 < (1 - b₁) * (1 - 2 * x) ^ 3 + d * x * (2 - 7 * x + 8 * x ^ 2 - 2 * x ^ 3) +
      d * (2 * b₁ + d) * x ^ 2 * (1 - x) ^ 2 := by
  have h3 : 0 ≤ d * (2 * b₁ + d) * x ^ 2 * (1 - x) ^ 2 := by positivity
  rcases le_or_gt x (1 / 2) with hx | hx
  · have hP : 0 < 2 - 7 * x + 8 * x ^ 2 - 2 * x ^ 3 := by
      nlinarith [sq_nonneg x, sq_nonneg (1 - 2 * x)]
    have h1 : 0 ≤ (1 - b₁) * (1 - 2 * x) ^ 3 := by
      apply mul_nonneg (by linarith); apply pow_nonneg; linarith
    have h2 : 0 < d * x * (2 - 7 * x + 8 * x ^ 2 - 2 * x ^ 3) := by positivity
    linarith
  · set u := 2 * x - 1 with hu
    have hu0 : 0 < u := by linarith
    have hu1 : u < d * x * (1 - x) := by nlinarith
    have hcube : (1 - b₁) * (1 - 2 * x) ^ 3 = -((1 - b₁) * u ^ 3) := by rw [hu]; ring
    have hu3 : (1 - b₁) * u ^ 3 ≤ u ^ 3 := by
      have : 0 < u ^ 3 := by positivity
      nlinarith
    have hu3' : u ^ 3 < d * x * (1 - x) * u ^ 2 := by
      have : 0 < u ^ 2 := by positivity
      nlinarith
    have hQ : 0 < 1 - 2 * x + 2 * x ^ 3 := by nlinarith [sq_nonneg (x - 3 / 5), sq_nonneg (x - 1)]
    have hid : d * x * (2 - 7 * x + 8 * x ^ 2 - 2 * x ^ 3) =
        d * x * (1 - x) * u ^ 2 + d * x * (1 - 2 * x + 2 * x ^ 3) := by rw [hu]; ring
    have : 0 < d * x * (1 - 2 * x + 2 * x ^ 3) := by positivity
    rw [hcube, hid]
    linarith

-- For `b₁ < b₂`, the fixed point `â` above the critical rate lies strictly between the two lower
-- fixed points below it: `a₁ < â < a₂`.
theorem IsFixedPointConfig.a₁_lt_hat_and_hat_lt_a₂ (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â)
    (hb : b₁ < b₂) : a₁ < â ∧ â < a₂ := by
  set d := b₂ - b₁ with hd
  have hd0 : 0 < d := by linarith
  have hd1 : d < 1 := by linarith [h.b₂_lt_one, h.b₁_nonneg]
  set s := 2 - b₁ - b₂ with hs
  have hs0 : 0 < s := by linarith [h.b₁_lt_one, h.b₂_lt_one]
  set M := mutationTerm b₁ b₂ with hM
  have hMmono : ∀ {x y}, 0 ≤ x → x < y → M y < M x := fun hx hxy =>
    mutationTerm_lt_of_lt hd0.le hd1 hx hxy
  -- the zero `xm` of `M`
  obtain ⟨xm, hxm, hMxm⟩ : ∃ xm ∈ Icc (0 : ℝ) 1, M xm = 0 := by
    have hc : ContinuousOn M (Icc 0 1) := (continuous_mutationTerm b₁ b₂).continuousOn
    exact intermediate_value_Icc' zero_le_one hc
      ⟨by simp only [hM, mutationTerm]; norm_num, by simp only [hM, mutationTerm]; norm_num⟩
  have hxm0 : 0 < xm := by
    rcases hxm.1.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at hMxm; simp [hM, mutationTerm] at hMxm
  have hMpos : ∀ x, 0 ≤ x → x < xm → 0 < M x := fun x hx hxx => hMxm ▸ hMmono hx hxx
  have hMneg : ∀ x, xm < x → M x < 0 := fun x hxx => hMxm ▸ hMmono hxm.1 hxx
  -- the interior zero `xs` of `Y_0`
  set xs := (1 - b₁) / s with hxs
  have hxs0 : 0 < xs := div_pos (by linarith [h.b₁_lt_one]) hs0
  have hxs1 : xs < 1 := (div_lt_one hs0).2 (by linarith [h.b₂_lt_one])
  have hMxs : M xs < 0 := by
    have : M xs = (1 - b₁ * b₂) * (b₁ - b₂) / s ^ 2 := by
      simp only [hM, mutationTerm, hxs]
      field_simp
      ring
    rw [this]
    apply div_neg_of_neg_of_pos _ (by positivity)
    apply mul_neg_of_pos_of_neg _ (by linarith)
    nlinarith [h.b₁_nonneg, h.b₁_lt_one, h.b₂_nonneg, h.b₂_lt_one]
  have hxmxs : xm < xs := by
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · linarith [hMmono hxs0.le hlt]
    · rw [heq] at hMxs; linarith
  have hnumer_pos : ∀ x, 0 < x → x < xs → 0 < numer b₁ b₂ x := by
    intro x hx0 hx
    unfold numer
    have : 0 < (1 - b₁) - s * x := by
      have : s * x < s * xs := mul_lt_mul_of_pos_left hx hs0
      rw [hxs, mul_div_cancel₀ _ hs0.ne'] at this
      linarith
    have : 0 < 1 - x := by linarith
    positivity
  have hnumer_xs : numer b₁ b₂ xs = 0 := by
    unfold numer; rw [hxs]; field_simp; ring
  -- `Y_μ < 0` on `[xm, xs]` for `μ > 0`
  have hneg_mid : ∀ μ, 0 < μ → ∀ x, xm ≤ x → x ≤ xs → field b₁ b₂ μ x < 0 := by
    intro μ hμ x hx1 hx2
    rw [field_eq_numer]
    rcases hx2.lt_or_eq with hlt | heq
    · have := hnumer_pos x (hxm0.trans_le hx1) hlt
      have hMx : M x ≤ 0 := by
        rcases hx1.lt_or_eq with h1 | h1
        · exact (hMneg x h1).le
        · rw [← h1, hMxm]
      nlinarith
    · rw [heq, hnumer_xs]
      have := mul_neg_of_pos_of_neg hμ hMxs
      simp only [hM] at this
      linarith
  -- `N / M` is strictly increasing on `(0, xm)`
  have hmono : StrictMonoOn (fun x => numer b₁ b₂ x / M x) (Ioo 0 xm) := by
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) xm, HasDerivAt (fun x => numer b₁ b₂ x / M x)
        ((((1 - 2 * x) * ((1 - b₁) - s * x) - s * x * (1 - x)) * M x -
          numer b₁ b₂ x * (-(2 - d) - 2 * d * x)) / M x ^ 2) x := by
      intro x hx
      have hN : HasDerivAt (numer b₁ b₂)
          ((1 - 2 * x) * ((1 - b₁) - s * x) - s * x * (1 - x)) x := by
        have h1 : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 * (1 - x) + x * (0 - 1)) x :=
          (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
        have h2 : HasDerivAt (fun x : ℝ => (1 - b₁) - s * x) (0 - s * 1) x :=
          (hasDerivAt_const x _).sub ((hasDerivAt_id x).const_mul s)
        have h3 := h1.mul h2
        have e : numer b₁ b₂ = fun y => y * (1 - y) * ((1 - b₁) - s * y) := by
          funext y; simp only [numer, hs]
        rw [e]
        convert h3 using 1
        ring
      have hMd : HasDerivAt M (-(2 - d) - 2 * d * x) x := by
        have h1 := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (2 - d))).sub
          (((hasDerivAt_id x).pow 2).const_mul d)
        have hfun : M = fun x : ℝ => 1 - (2 - d) * id x - d * id x ^ 2 := by
          funext y; simp only [hM, mutationTerm_eq, hd, id]
        rw [hfun]
        convert h1 using 1
        simp
        ring
      exact hN.div hMd (hMpos x hx.1.le hx.2).ne'
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 xm)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hderiv x hx).deriv]
      apply div_pos _ (pow_pos (hMpos x hx.1.le hx.2) 2)
      have hx1 : x < 1 := hx.2.trans (hxmxs.trans hxs1)
      have hmx : 0 < 1 - (2 - d) * x - d * x ^ 2 := by
        have := hMpos x hx.1.le hx.2; simp only [hM, mutationTerm_eq, ← hd] at this; exact this
      have key := numer_deriv_pos h.b₁_nonneg h.b₁_lt_one hd0 hx.1 hx1 hmx
      have hMx : M x = 1 - (2 - d) * x - d * x ^ 2 := by simp only [hM, mutationTerm_eq, hd]
      rw [hMx]
      unfold numer
      have : s = 2 - 2 * b₁ - d := by rw [hs, hd]; ring
      rw [this]
      convert key using 1
      ring
  -- uniqueness and existence of a zero of `Y_μ` in `(0, xm)` for `μ > 0`
  have huniq : ∀ μ, ∀ y ∈ Ioo (0 : ℝ) xm, ∀ z ∈ Ioo (0 : ℝ) xm,
      field b₁ b₂ μ y = 0 → field b₁ b₂ μ z = 0 → y = z := by
    intro μ y hy z hz hfy hfz
    apply hmono.injOn hy hz
    simp only
    rw [field_eq_numer] at hfy hfz
    have hMy := (hMpos y hy.1.le hy.2).ne'
    have hMz := (hMpos z hz.1.le hz.2).ne'
    have e1 : numer b₁ b₂ y / M y = μ := by
      rw [div_eq_iff hMy]; simp only [hM]; linarith
    have e2 : numer b₁ b₂ z / M z = μ := by
      rw [div_eq_iff hMz]; simp only [hM]; linarith
    rw [e1, e2]
  have hexists : ∀ μ, 0 < μ → ∃ y ∈ Ioo (0 : ℝ) xm, field b₁ b₂ μ y = 0 := by
    intro μ hμ
    have hc := (continuous_field b₁ b₂ μ).continuousOn (s := Icc 0 xm)
    have hxmneg : field b₁ b₂ μ xm < 0 := hneg_mid μ hμ xm le_rfl hxmxs.le
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hxm.1 hc
      ⟨hxmneg.le, by rw [field_at_zero]; exact hμ.le⟩
    refine ⟨y, ⟨?_, ?_⟩, hy0⟩
    · rcases hy.1.lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0, field_at_zero] at hy0; exact absurd hy0 hμ.ne'
    · rcases hy.2.lt_or_eq with h0 | h0
      · exact h0
      · rw [h0] at hy0; linarith
  -- `â ∈ (0, xm)`
  have hhat : â ∈ Ioo (0 : ℝ) xm := by
    obtain ⟨y, hy, hy0⟩ := hexists μ₂ h.μ₂_pos
    have := (h.field_μ₂_eq_zero_iff y ⟨hy.1.le, (hy.2.trans hxmxs).le.trans hxs1.le⟩).1 hy0
    rw [← this]; exact hy
  -- `a₂ ≥ xs`, and `a₁ < â`
  rcases h.μ₁_nonneg.lt_or_eq with hμ₁ | hμ₁
  · obtain ⟨z, hz, hz0⟩ := hexists μ₁ hμ₁
    have hz1 : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, (hz.2.trans hxmxs).le.trans hxs1.le⟩
    have ha₁0 : 0 < a₁ := by
      rcases h.a₁_nonneg.lt_or_eq with h0 | h0
      · exact h0
      · have := h.field_a₁; rw [← h0, field_at_zero] at this; exact absurd this hμ₁.ne'
    have ha₁z : a₁ ≤ z := by
      rcases (h.field_μ₁_eq_zero_iff z hz1).1 hz0 with e | e | e
      · exact e.ge
      · rw [e]; exact h.a₁_lt_a₂.le
      · rw [e]; exact (h.a₁_lt_a₂.trans h.a₂_lt_a₃).le
    have ha₁m : a₁ ∈ Ioo (0 : ℝ) xm := ⟨ha₁0, ha₁z.trans_lt hz.2⟩
    have ha₂ : xs < a₂ := by
      by_contra hle
      push Not at hle
      rcases lt_or_ge a₂ xm with h2 | h2
      · have := huniq μ₁ a₁ ha₁m a₂ ⟨ha₁0.trans h.a₁_lt_a₂, h2⟩ h.field_a₁ h.field_a₂
        exact absurd this h.a₁_lt_a₂.ne
      · have := hneg_mid μ₁ hμ₁ a₂ h2 hle
        rw [h.field_a₂] at this; exact lt_irrefl _ this
    refine ⟨?_, hhat.2.trans (hxmxs.trans ha₂)⟩
    have hpos : 0 < field b₁ b₂ μ₂ a₁ := by
      rw [field_eq_add, show field b₁ b₂ 0 a₁ = field b₁ b₂ μ₁ a₁ - μ₁ * mutationTerm b₁ b₂ a₁ by
        rw [field_eq_add b₁ b₂ μ₁ a₁]; ring, h.field_a₁]
      have := hMpos a₁ ha₁0.le ha₁m.2
      simp only [hM] at this
      nlinarith [h.μ₁_lt_μ₂]
    rcases lt_trichotomy a₁ â with h1 | h1 | h1
    · exact h1
    · rw [h1, h.field_hat] at hpos; exact absurd hpos (lt_irrefl _)
    · exact absurd hpos (not_lt.2 (h.field_μ₂_neg_of_hat_lt h1 h.a₁_mem.2).le)
  · -- `μ₁ = 0`: the zeros are `0`, `xs` and `1`
    have hzero : ∀ y ∈ Icc (0 : ℝ) 1, field b₁ b₂ μ₁ y = 0 → y = 0 ∨ y = 1 ∨ y = xs := by
      intro y hy hy0
      rw [← hμ₁, field_eq_numer, zero_mul, add_zero, neg_eq_zero] at hy0
      unfold numer at hy0
      rcases mul_eq_zero.1 hy0 with h1 | h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl (by linarith))
      · right; right
        rw [hxs, eq_div_iff hs0.ne']
        linarith
    have ha₂ : a₂ = xs := by
      rcases hzero a₂ h.a₂_mem h.field_a₂ with e | e | e
      · linarith [h.a₁_nonneg, h.a₁_lt_a₂]
      · linarith [h.a₂_lt_a₃, h.a₃_le_one]
      · exact e
    have ha₁ : a₁ = 0 := by
      rcases hzero a₁ h.a₁_mem h.field_a₁ with e | e | e
      · exact e
      · linarith [h.a₁_lt_a₂, h.a₂_lt_a₃, h.a₃_le_one]
      · linarith [h.a₁_lt_a₂]
    exact ⟨ha₁ ▸ h.hat_pos, ha₂ ▸ hhat.2.trans hxmxs⟩

namespace IsFixedPointConfig

variable (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â)
include h

-- For `b₂ < b₁`, the fixed point `â` lies in `(a₂, a₃)`.
theorem a₂_lt_hat_and_hat_lt_a₃ (hb : b₂ < b₁) : a₂ < â ∧ â < a₃ := by
  have := h.mirror.a₁_lt_hat_and_hat_lt_a₂ hb
  constructor <;> linarith [this.1, this.2]

-- For `b₁ = b₂`, `â = a₂ = 1/2`.
theorem hat_eq_half_and_a₂_eq_half (hb : b₁ = b₂) : â = 1 / 2 ∧ a₂ = 1 / 2 := by
  subst hb
  have hhalf : ∀ μ, field b₁ b₁ μ (1 / 2) = 0 := fun μ => by rw [field_half]; ring
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨((h.field_μ₂_eq_zero_iff _ hmem).1 (hhalf μ₂)).symm, ?_⟩
  have hm := h.mirror
  -- `1 - a₃` and `1 - a₁` are zeros of the same field
  have z3 : field b₁ b₁ μ₁ (1 - a₃) = 0 := by
    have := hm.field_a₁; exact this
  have z1 : field b₁ b₁ μ₁ (1 - a₁) = 0 := by
    have := hm.field_a₃; exact this
  have m3 : (1 - a₃) ∈ Icc (0 : ℝ) 1 := hm.a₁_mem
  have m1 : (1 - a₁) ∈ Icc (0 : ℝ) 1 := hm.a₃_mem
  have h12 := h.a₁_lt_a₂
  have h23 := h.a₂_lt_a₃
  rcases (h.field_μ₁_eq_zero_iff _ hmem).1 (hhalf μ₁) with e | e | e
  · exfalso
    rcases (h.field_μ₁_eq_zero_iff _ m3).1 z3 with f | f | f <;> linarith
  · exact e.symm
  · exfalso
    rcases (h.field_μ₁_eq_zero_iff _ m1).1 z1 with f | f | f <;> linarith

-- In every case `a₁ < â`.
theorem a₁_lt_hat : a₁ < â := by
  rcases lt_trichotomy b₁ b₂ with hb | hb | hb
  · exact (h.a₁_lt_hat_and_hat_lt_a₂ hb).1
  · rw [(h.hat_eq_half_and_a₂_eq_half hb).1, ← (h.hat_eq_half_and_a₂_eq_half hb).2]
    exact h.a₁_lt_a₂
  · exact h.a₁_lt_a₂.trans (h.a₂_lt_hat_and_hat_lt_a₃ hb).1

private theorem hat_lt_a₃ : â < a₃ := by
  rcases lt_trichotomy b₁ b₂ with hb | hb | hb
  · exact (h.a₁_lt_hat_and_hat_lt_a₂ hb).2.trans h.a₂_lt_a₃
  · rw [(h.hat_eq_half_and_a₂_eq_half hb).1, ← (h.hat_eq_half_and_a₂_eq_half hb).2]
    exact h.a₂_lt_a₃
  · exact (h.a₂_lt_hat_and_hat_lt_a₃ hb).2

end IsFixedPointConfig

/-- **The order of the fixed points.** In the fixed-point configuration, `a₁ < â < a₂` when
`b₁ < b₂`, `a₂ < â < a₃` when `b₂ < b₁`, and `â = a₂ = 1/2` when `b₁ = b₂`.

Source: A. Y. Vlasic, "Markovian Switching of Mutation Rates in Evolutionary Network Dynamics",
International Game Theory Review 23(3) (2021) 2150001, https://doi.org/10.1142/S0219198921500018;
numbering of arXiv:2005.00900v1 (the version read), Section 2.1, which states the two orders and
`â = a₂` for `b₁ = b₂`, for `μ₁` below and `μ₂` above the critical rate of the bifurcation; their
derivation from the zero sets and the value `1/2` are derived here. -/
theorem IsFixedPointConfig.order (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â) :
    (b₁ < b₂ → a₁ < â ∧ â < a₂) ∧ (b₂ < b₁ → a₂ < â ∧ â < a₃) ∧
      (b₁ = b₂ → â = 1 / 2 ∧ a₂ = 1 / 2) :=
  ⟨h.a₁_lt_hat_and_hat_lt_a₂, h.a₂_lt_hat_and_hat_lt_a₃, h.hat_eq_half_and_a₂_eq_half⟩

/-! ### The flows of the regimes -/

private theorem exists_lipschitzOnWith_field (b₁ b₂ μ : ℝ) :
    ∃ K, LipschitzOnWith K (field b₁ b₂ μ) (Icc 0 1) :=
  (locallyLipschitz_field b₁ b₂ μ).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_Icc

-- A solution of `x' = Y_μ(x)` on `t ≥ 0` from `y ∈ [0, 1]` stays in `[0, 1]`.
theorem exists_flow {μ y : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ x : ℝ → ℝ, x 0 = y ∧ (∀ t ∈ Ici (0 : ℝ), x t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivAt x (field b₁ b₂ μ (x t)) t := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_field b₁ b₂ μ
  exact MathlibExt.Analysis.ODE.exists_forall_hasDerivAt_mem_Icc zero_le_one hK
    (by rw [field_at_zero]; exact hμ.1) (by rw [field_at_one]; linarith [hμ.1]) 0 hy

/-- **Flow of the replicator–mutator field.** For `μ ∈ [0, 1]` and `y ∈ [0, 1]`,
`t ↦ flow b₁ b₂ μ y t` is a chosen solution of `x' = Y_μ(x)` (`field`) on `t ≥ 0` with `x(0) = y`
that stays in `[0, 1]`; its values at negative times are not specified. For other `μ` or `y` it is
the constant `y`.

Source: introduced here, for the dynamic between the switches of the mutation rate of A. Y. Vlasic,
"Markovian Switching of Mutation Rates in Evolutionary Network Dynamics", International Game Theory
Review 23(3) (2021) 2150001, https://doi.org/10.1142/S0219198921500018; numbering of
arXiv:2005.00900v1 (the version read), Section 2.2, which is stated there for the differential
equation `x' = Y_μ(x)` on `[0, 1]`. -/
noncomputable def flow (b₁ b₂ μ y t : ℝ) : ℝ :=
  if h : μ ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 then
    (exists_flow (b₁ := b₁) (b₂ := b₂) h.1 h.2).choose t
  else y

section Flow

variable {y : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
include hμ hy

private theorem flow_spec : flow b₁ b₂ μ y 0 = y ∧ (∀ t ∈ Ici (0 : ℝ), flow b₁ b₂ μ y t ∈ Icc
    (0 : ℝ) 1) ∧
    ∀ t ∈ Ici (0 : ℝ), HasDerivAt (flow b₁ b₂ μ y) (field b₁ b₂ μ (flow b₁ b₂ μ y t)) t := by
  have e : flow b₁ b₂ μ y = (exists_flow (b₁ := b₁) (b₂ := b₂) hμ hy).choose := by
    funext t; simp only [flow, dite_eq_left_of_eq_true (eq_true (And.intro hμ hy))]
  rw [e]
  exact (exists_flow hμ hy).choose_spec

-- The flow starts at `y`.
theorem flow_zero : flow b₁ b₂ μ y 0 = y := (flow_spec hμ hy).1

-- The flow stays in `[0, 1]`.
theorem flow_mem {t : ℝ} (ht : 0 ≤ t) : flow b₁ b₂ μ y t ∈ Icc (0 : ℝ) 1 :=
  (flow_spec hμ hy).2.1 t ht

private theorem hasDerivAt_flow {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (flow b₁ b₂ μ y) (field b₁ b₂ μ (flow b₁ b₂ μ y t)) t := (flow_spec hμ hy).2.2 t ht

private theorem isIntegralCurveOn_flow :
    IsIntegralCurveOn (flow b₁ b₂ μ y) (fun _ => field b₁ b₂ μ) (Ici 0) :=
  fun _t ht => (hasDerivAt_flow hμ hy ht).hasDerivWithinAt

-- The flow is continuous on `[0, ∞)`.
theorem continuousOn_flow : ContinuousOn (flow b₁ b₂ μ y) (Ici 0) :=
  fun _t ht => (hasDerivAt_flow hμ hy ht).continuousAt.continuousWithinAt

-- Any solution on `[0, ∞)` from `y` is the flow.
private theorem eq_flow_of_isIntegralCurveOn {x : ℝ → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => field b₁ b₂ μ) (Ici 0)) (hx0 : x 0 = y) {t : ℝ}
    (ht : 0 ≤ t) : x t = flow b₁ b₂ μ y t :=
  MathlibExt.Analysis.ODE.eqOn_Ici_of_isIntegralCurveOn (locallyLipschitz_field b₁ b₂ μ) hx
    (isIntegralCurveOn_flow hμ hy) (by rw [hx0, flow_zero hμ hy]) ht

private theorem flow_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow b₁ b₂ μ y (s + t) = flow b₁ b₂ μ (flow b₁ b₂ μ y s) t := by
  have hys := flow_mem (b₁ := b₁) (b₂ := b₂) hμ hy hs
  refine eq_flow_of_isIntegralCurveOn hμ hys (x := fun r => flow b₁ b₂ μ y (s + r)) ?_
    (by simp) ht
  intro r hr
  exact ((hasDerivAt_flow (b₁ := b₁) (b₂ := b₂) hμ hy (add_nonneg hs hr)).comp_const_add s
    r).hasDerivWithinAt

-- The flow commutes with exchanging the two types.
theorem flow_one_sub {t : ℝ} (ht : 0 ≤ t) :
    flow b₂ b₁ μ (1 - y) t = 1 - flow b₁ b₂ μ y t := by
  have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  refine (eq_flow_of_isIntegralCurveOn hμ hy' (x := fun r => 1 - flow b₁ b₂ μ y r) ?_
    (by simp [flow_zero hμ hy]) ht).symm
  intro r hr
  have h := ((hasDerivAt_flow (b₁ := b₁) (b₂ := b₂) hμ hy hr).const_sub 1).hasDerivWithinAt
    (s := Ici 0)
  rw [← field_one_sub] at h
  simpa using h

-- **Increasing towards a zero.** If `Y_μ > 0` on `[y, z)` and `Y_μ(z) = 0`, the flow from `y`
-- is monotone and stays in `[y, z]`.
theorem flow_monotoneOn {z : ℝ} (hyz : y ≤ z) (hz : field b₁ b₂ μ z = 0)
    (hpos : ∀ w ∈ Ico y z, 0 < field b₁ b₂ μ w) :
    MonotoneOn (flow b₁ b₂ μ y) (Ici 0) ∧ ∀ t ∈ Ici (0 : ℝ), flow b₁ b₂ μ y t ∈ Icc y z := by
  have h0 := flow_zero (b₁ := b₁) (b₂ := b₂) hμ hy
  obtain ⟨h1, h2, -⟩ := MathlibExt.Analysis.ODE.tendsto_of_forall_mem_Ico_pos
    (locallyLipschitz_field b₁ b₂ μ) (isIntegralCurveOn_flow hμ hy) (a := z) (by rw [h0]; exact hyz)
    hz (by rw [h0]; exact hpos)
  exact ⟨h1, fun t ht => by have := h2 t ht; rwa [h0] at this⟩

-- **The flow does not reach the zero it increases towards.**
theorem flow_lt {z : ℝ} (hyz : y < z) (hz1 : z ≤ 1) (hz : field b₁ b₂ μ z = 0)
    (hpos : ∀ w ∈ Ico y z, 0 < field b₁ b₂ μ w) {t : ℝ} (ht : 0 ≤ t) :
    flow b₁ b₂ μ y t < z := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_field b₁ b₂ μ
  have hmem := (flow_monotoneOn hμ hy hyz.le hz hpos).2
  have hz0 : z ∈ Icc (0 : ℝ) 1 := ⟨hy.1.trans hyz.le, hz1⟩
  set x := flow b₁ b₂ μ y
  set g : ℝ → ℝ := fun r => (z - x r) * Real.exp (K * r)
  have hg : ∀ r ∈ Ici (0 : ℝ), HasDerivAt g
      (-field b₁ b₂ μ (x r) * Real.exp (K * r) + (z - x r) * (Real.exp (K * r) * K)) r := by
    intro r hr
    have h1 : HasDerivAt (fun r => z - x r) (-field b₁ b₂ μ (x r)) r := by
      simpa using (hasDerivAt_flow (b₁ := b₁) (b₂ := b₂) hμ hy hr).const_sub z
    have h2 : HasDerivAt (fun r : ℝ => Real.exp (K * r)) (Real.exp (K * r) * K) r := by
      simpa using ((hasDerivAt_id r).const_mul (K : ℝ)).exp
    exact h1.mul h2
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun r hr => (hg r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hg r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' := interior_subset hr
      rw [(hg r hr').deriv]
      have hxr : x r ∈ Icc (0 : ℝ) 1 := flow_mem hμ hy hr'
      have hlip : field b₁ b₂ μ (x r) ≤ K * (z - x r) := by
        have h1 := hK.dist_le_mul (x r) hxr z hz0
        rw [Real.dist_eq, Real.dist_eq, hz, sub_zero] at h1
        have h2 : |x r - z| = z - x r := by
          rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [(hmem r hr').2])
        rw [h2] at h1
        exact (le_abs_self _).trans h1
      have he := Real.exp_pos (K * r)
      nlinarith
  have hg0 : g 0 = z - y := by simp [g, x, flow_zero hμ hy]
  have hgt : z - y ≤ g t := hg0 ▸ hmono self_mem_Ici ht ht
  have he := Real.exp_pos (K * t)
  by_contra hle
  push Not at hle
  have : g t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) he.le
  linarith

-- **Crossing time.** If moreover `Y_μ ≥ c > 0` on `[y, w]`, the flow is at least `w` from time
-- `(w - y) / c` on.
theorem le_flow {z w c : ℝ} (hyz : y ≤ z) (hz : field b₁ b₂ μ z = 0)
    (hpos : ∀ v ∈ Ico y z, 0 < field b₁ b₂ μ v) (hc : 0 < c)
    (hcw : ∀ v ∈ Icc y w, c ≤ field b₁ b₂ μ v) {t : ℝ} (ht0 : 0 ≤ t) (ht : (w - y) / c ≤ t) :
    w ≤ flow b₁ b₂ μ y t := by
  obtain ⟨hmono, hmem⟩ := flow_monotoneOn hμ hy hyz hz hpos
  rcases le_or_gt w y with hwy | hyw
  · exact hwy.trans (hmem t ht0).1
  set T := (w - y) / c
  have hT : 0 ≤ T := div_nonneg (by linarith) hc.le
  suffices hTw : w ≤ flow b₁ b₂ μ y T from hTw.trans (hmono hT ht0 ht)
  by_contra hlt
  push Not at hlt
  have hin : ∀ r ∈ Icc 0 T, flow b₁ b₂ μ y r ∈ Icc y w := fun r hr =>
    ⟨(hmem r hr.1).1, ((hmono hr.1 hT hr.2).trans hlt.le)⟩
  have key := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv (f := flow b₁ b₂ μ y)
    ((continuousOn_flow hμ hy).mono fun r hr => hr.1)
    (fun r hr => (hasDerivAt_flow hμ hy (interior_subset hr).1).differentiableAt
      |>.differentiableWithinAt)
    (C := c) (fun r hr => by
      rw [(hasDerivAt_flow hμ hy (interior_subset hr).1).deriv]
      exact hcw _ (hin r (interior_subset hr)))
    0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩ hT
  rw [flow_zero hμ hy, sub_zero, mul_div_cancel₀ _ hc.ne'] at key
  linarith

end Flow

section FlowNeg

variable {y : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
include hμ hy

-- **Decreasing towards a zero**, the mirror of `flow_monotoneOn`.
theorem flow_antitoneOn {z : ℝ} (hzy : z ≤ y) (hz : field b₁ b₂ μ z = 0)
    (hneg : ∀ w ∈ Ioc z y, field b₁ b₂ μ w < 0) :
    AntitoneOn (flow b₁ b₂ μ y) (Ici 0) ∧ ∀ t ∈ Ici (0 : ℝ), flow b₁ b₂ μ y t ∈ Icc z y := by
  have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨h1, h2⟩ := flow_monotoneOn (b₁ := b₂) (b₂ := b₁) hμ hy' (z := 1 - z) (by linarith)
    (by rw [field_one_sub, hz, neg_zero])
    (fun w hw => by
      have := hneg (1 - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩
      rw [show w = 1 - (1 - w) by ring, field_one_sub]; linarith)
  refine ⟨fun r hr s hs hrs => ?_, fun t ht => ?_⟩
  · have := h1 hr hs hrs
    rw [flow_one_sub hμ hy hr, flow_one_sub hμ hy hs] at this
    linarith
  · have := h2 t ht
    rw [flow_one_sub hμ hy ht] at this
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

-- The decreasing flow does not reach the zero it decreases towards.
theorem lt_flow {z : ℝ} (hzy : z < y) (hz0 : 0 ≤ z) (hz : field b₁ b₂ μ z = 0)
    (hneg : ∀ w ∈ Ioc z y, field b₁ b₂ μ w < 0) {t : ℝ} (ht : 0 ≤ t) :
    z < flow b₁ b₂ μ y t := by
  have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have := flow_lt (b₁ := b₂) (b₂ := b₁) hμ hy' (z := 1 - z) (by linarith) (by linarith)
    (by rw [field_one_sub, hz, neg_zero])
    (fun w hw => by
      have := hneg (1 - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩
      rw [show w = 1 - (1 - w) by ring, field_one_sub]; linarith) ht
  rw [flow_one_sub hμ hy ht] at this
  linarith

-- Crossing time of the decreasing flow, the mirror of `le_flow`.
theorem flow_le {z w c : ℝ} (hzy : z ≤ y) (hz : field b₁ b₂ μ z = 0)
    (hneg : ∀ v ∈ Ioc z y, field b₁ b₂ μ v < 0) (hc : 0 < c)
    (hcw : ∀ v ∈ Icc w y, field b₁ b₂ μ v ≤ -c) {t : ℝ} (ht0 : 0 ≤ t) (ht : (y - w) / c ≤ t) :
    flow b₁ b₂ μ y t ≤ w := by
  have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have := le_flow (b₁ := b₂) (b₂ := b₁) hμ hy' (z := 1 - z) (w := 1 - w) (by linarith)
    (by rw [field_one_sub, hz, neg_zero])
    (fun v hv => by
      have := hneg (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
      rw [show v = 1 - (1 - v) by ring, field_one_sub]; linarith) hc
    (fun v hv => by
      have := hcw (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
      rw [show v = 1 - (1 - v) by ring, field_one_sub]; linarith) (t := t) ht0
    (by rw [show 1 - w - (1 - y) = y - w by ring]; exact ht)
  rw [flow_one_sub hμ hy ht0] at this
  linarith

end FlowNeg

-- The flow from a zero of the field stays there.
theorem flow_eq_self_of_field_eq_zero {μ y : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hz : field b₁ b₂ μ y = 0) {t : ℝ} (ht : 0 ≤ t) : flow b₁ b₂ μ y t = y :=
  (eq_flow_of_isIntegralCurveOn hμ hy (x := fun _ => y)
    (fun r _ => by simpa [hz] using hasDerivWithinAt_const r (Ici (0 : ℝ)) y) rfl ht).symm

end Domains.Biology.Dynamics.SwitchedReplicatorMutator
