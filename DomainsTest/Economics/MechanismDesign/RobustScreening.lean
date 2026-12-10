/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.RobustScreening
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for joint screening with known marginals

Selling one good: the types and the allocations are the unit interval, a type being the buyer's
value and an allocation the quantity of the good, with utility `u(a, θ) = a θ`.

* Posting a price `p`, selling one unit to the types `θ ≥ p` at the price `p`, is a mechanism;
  allocating by type at a flat payment `1/2` is not, as the type `0` would lose.
* Under the prior concentrated on the value `1`, posting the price `1` is optimal, and the optimal
  revenue is `1`.
* With two goods and these priors, separate screening with the price `1/2` for each good is a
  mechanism of the joint environment that earns `1` under every joint prior with these
  marginals, its worst-case revenue being `1`; with the price `1` it earns `R* = 2`.
-/

namespace DomainsTest.Economics.MechanismDesign.RobustScreening

open MeasureTheory Set Domains.Economics.MechanismDesign.RobustScreening

-- The unit interval.
private abbrev U : Type := Icc (0 : ℝ) 1

private def top : U := ⟨1, by norm_num, by norm_num⟩

private def bot : U := ⟨0, by norm_num, by norm_num⟩

-- The product of two values in the unit interval is Lipschitz.
private theorem lipschitzWith_mul : LipschitzWith 2 fun p : U × U => (p.1 : ℝ) * p.2 := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  obtain ⟨⟨a, ha0, ha1⟩, ⟨b, hb0, hb1⟩⟩ := p
  obtain ⟨⟨c, hc0, hc1⟩, ⟨d, hd0, hd1⟩⟩ := q
  simp only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]
  have hsplit : a * b - c * d = a * (b - d) + d * (a - c) := by ring
  have h1 : |a * b - c * d| ≤ |a - c| + |b - d| := by
    rw [hsplit]
    calc |a * (b - d) + d * (a - c)| ≤ |a * (b - d)| + |d * (a - c)| := abs_add_le _ _
      _ = a * |b - d| + d * |a - c| := by rw [abs_mul, abs_mul, abs_of_nonneg ha0,
          abs_of_nonneg hd0]
      _ ≤ 1 * |b - d| + 1 * |a - c| := by gcongr
      _ = |a - c| + |b - d| := by ring
  have h2 := le_max_left |a - c| |b - d|
  have h3 := le_max_right |a - c| |b - d|
  push_cast
  linarith

-- Selling one good.
private noncomputable def sale : ScreeningEnvironment U U where
  utility a θ := (a : ℝ) * θ
  exists_lipschitzWith := ⟨2, lipschitzWith_mul⟩

-- The allocation `a` for sure.
private noncomputable def sure (a : U) : ProbabilityMeasure U := ⟨Measure.dirac a, inferInstance⟩

private theorem expectedUtility_sure (a θ : U) : sale.expectedUtility (sure a) θ = (a : ℝ) * θ := by
  simp [ScreeningEnvironment.expectedUtility, sure, sale]

-- Posting the price `p`.
private noncomputable def postedAllocation (p : ℝ) (θ : U) : ProbabilityMeasure U :=
  if p ≤ (θ : ℝ) then sure top else sure bot

private noncomputable def postedPayment (p : ℝ) (θ : U) : ℝ :=
  if p ≤ (θ : ℝ) then p else 0

private theorem expectedUtility_postedAllocation (p : ℝ) (θ θ' : U) :
    sale.expectedUtility (postedAllocation p θ') θ = if p ≤ (θ' : ℝ) then (θ : ℝ) else 0 := by
  unfold postedAllocation
  split_ifs <;> simp [expectedUtility_sure, top, bot]

private theorem measurable_postedPayment (p : ℝ) : Measurable (postedPayment p) :=
  Measurable.ite (measurableSet_le measurable_const measurable_subtype_coe) measurable_const
    measurable_const

-- Posting a price is a mechanism.
private theorem isMechanism_posted (p : ℝ) :
    sale.IsMechanism (postedAllocation p) (postedPayment p) := by
  refine ⟨measurable_postedPayment p, fun θ θ' => ?_, fun θ => ?_⟩
  · rw [expectedUtility_postedAllocation, expectedUtility_postedAllocation]
    unfold postedPayment
    split_ifs <;> linarith
  · rw [expectedUtility_postedAllocation]
    unfold postedPayment
    split_ifs <;> linarith

example : sale.IsMechanism (postedAllocation (1 / 2)) (postedPayment (1 / 2)) :=
  isMechanism_posted (1 / 2)

-- Allocating by type at a flat payment `1/2` violates (IR) at the type `0`.
example : ¬ sale.IsMechanism (postedAllocation (1 / 2)) fun _ => 1 / 2 := by
  intro h
  have hir := h.2.2 bot
  rw [expectedUtility_postedAllocation] at hir
  norm_num [bot] at hir

-- The prior concentrated on the value `1`.
private noncomputable def atTop : ProbabilityMeasure U := sure top

private theorem integral_atTop (f : U → ℝ) : ∫ θ, f θ ∂(atTop : Measure U) = f top := by
  simp [atTop, sure]

-- Under that prior, posting the price `1` is optimal: every mechanism charges the value `1` at
-- most its expected utility, which is at most `1`.
private theorem isOptimalMechanism_posted_one :
    sale.IsOptimalMechanism atTop (postedAllocation 1) (postedPayment 1) := by
  refine ⟨isMechanism_posted 1, fun x t h => ?_⟩
  have hu : ∀ a θ, |sale.utility a θ| ≤ 1 := fun a θ => by
    obtain ⟨a, ha0, ha1⟩ := a
    obtain ⟨θ, hθ0, hθ1⟩ := θ
    show |a * θ| ≤ 1
    rw [abs_of_nonneg (mul_nonneg ha0 hθ0)]
    nlinarith
  have hir := h.2.2 top
  have hb := (abs_le.1 (sale.abs_expectedUtility_le hu (x top) top)).2
  have hp : postedPayment 1 top = 1 := by simp [postedPayment, top]
  rw [integral_atTop, integral_atTop, hp]
  linarith

private theorem optimalRevenue_atTop : sale.optimalRevenue atTop = 1 := by
  rw [← sale.integral_eq_optimalRevenue isOptimalMechanism_posted_one, integral_atTop]
  simp [postedPayment, top]

example : sale.optimalRevenue atTop = 1 := optimalRevenue_atTop

-- Two goods, each with the value `1` for sure.
private noncomputable def goods : Fin 2 → ScreeningEnvironment U U := fun _ => sale

private noncomputable def priors : Fin 2 → ProbabilityMeasure U := fun _ => atTop

-- Separate screening with the price `1/2` is a mechanism of the joint environment.
example : IsJointMechanism goods (separateAllocation fun _ => postedAllocation (1 / 2))
    (separatePayment fun _ => postedPayment (1 / 2)) :=
  (isJointMechanism_separate_and_integral_separatePayment_eq goods priors
    fun _ => isMechanism_posted (1 / 2)).1

-- It earns `1` under every joint prior with these marginals, and its worst-case revenue is `1`.
example : (∀ μ ∈ marginalSet priors, ∫ θ, separatePayment (fun _ => postedPayment (1 / 2)) θ
      ∂(μ : Measure (Fin 2 → U)) = 1) ∧
    worstCaseRevenue priors (separatePayment fun _ => postedPayment (1 / 2)) = 1 := by
  obtain ⟨-, ⟨h, hw⟩, -⟩ := isJointMechanism_separate_and_integral_separatePayment_eq goods priors
    fun _ => isMechanism_posted (1 / 2)
  have hsum : ∑ g : Fin 2, ∫ s, postedPayment (1 / 2) s ∂(priors g : Measure U) = 1 := by
    simp only [priors, integral_atTop, postedPayment, top, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  exact ⟨fun μ hμ => (h μ hμ).trans hsum, hw.trans hsum⟩

-- With the optimal price `1` for each good it earns `R* = 2` under every joint prior with these
-- marginals, for instance the product of the marginals.
example : ∫ θ, separatePayment (fun _ => postedPayment 1) θ
      ∂(Measure.pi fun g => (priors g : Measure U)) = 2 := by
  obtain ⟨-, -, h⟩ := isJointMechanism_separate_and_integral_separatePayment_eq goods priors
    fun _ => isMechanism_posted 1
  have hR : separateOptimalRevenue goods priors = 2 := by
    have h1 : ∀ g, (goods g).optimalRevenue (priors g) = 1 := fun _ => optimalRevenue_atTop
    simp only [separateOptimalRevenue, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  exact ((h fun _ => isOptimalMechanism_posted_one).1 _ (pi_mem_marginalSet priors)).trans hR

example (a θ : Fin 2 → U) :
    (jointEnvironment goods).utility a θ = ∑ g : Fin 2, (a g : ℝ) * (θ g : ℝ) := rfl

end DomainsTest.Economics.MechanismDesign.RobustScreening
