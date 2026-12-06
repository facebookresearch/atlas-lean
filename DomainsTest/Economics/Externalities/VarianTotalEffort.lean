/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Externalities.VarianTotalEffort
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Tests for `Domains.Economics.Externalities.VarianTotalEffort`

Reliability `P t = 1 - exp (-t)` for `t ≥ 0`. Agent `0` has benefit `10` and unit cost `2`
(ratio `5`), agent `1` has benefit `1` and unit cost `1` (ratio `1`). Their stand-alone optima are
`log 5` and `0`, and the unique equilibrium has agent `0` alone exert `log 5`, although agent `1`
has the lower cost. Adding an agent `2` with benefit `20` and cost `2` (ratio `10`) cannot lower
equilibrium reliability under total effort.
-/

namespace DomainsTest.Economics.Externalities.VarianTotalEffort

open Finset MathlibExt.GameTheory MathlibExt.Economics.SystemReliability
open Domains.Economics.Externalities.VarianTotalEffort
open Set (Ici mem_Ici)
open scoped NNReal

noncomputable def expRel (t : ℝ) : ℝ := 1 - Real.exp (-max t 0)

theorem expRel_of_nonneg {t : ℝ} (ht : 0 ≤ t) : expRel t = 1 - Real.exp (-t) := by
  rw [expRel, max_eq_left ht]

theorem expRel_monotone : Monotone expRel := fun _ _ hab =>
  sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg (max_le_max hab le_rfl))) 1

theorem expRel_mem_Icc (t : ℝ) : expRel t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_right _ _))),
    sub_le_self _ (Real.exp_pos _).le⟩

theorem strictConcaveOn_expRel : StrictConcaveOn ℝ (Ici 0) expRel := by
  refine ⟨convex_Ici 0, fun a ha b hb hab s t hs ht hst => ?_⟩
  have ha' := mem_Ici.1 ha
  have hb' := mem_Ici.1 hb
  have hsa : (0 : ℝ) ≤ s • a + t • b := by simp only [smul_eq_mul]; positivity
  rw [expRel_of_nonneg ha', expRel_of_nonneg hb', expRel_of_nonneg hsa]
  have h := strictConvexOn_exp.2 (Set.mem_univ (-a)) (Set.mem_univ (-b))
    (neg_injective.ne hab) hs ht hst
  simp only [smul_eq_mul] at h ⊢
  rw [show s * -a + t * -b = -(s * a + t * b) by ring] at h
  linarith

theorem differentiableOn_expRel : DifferentiableOn ℝ expRel (Ici 0) :=
  (by fun_prop : Differentiable ℝ fun t : ℝ => 1 - Real.exp (-t)).differentiableOn.congr
    fun t ht => expRel_of_nonneg ht

/-- Two agents: benefits `10, 1`, unit costs `2, 1`. -/
noncomputable def G2 : Params (Fin 2) where
  P := expRel
  monotone_P := expRel_monotone
  P_mem_Icc := expRel_mem_Icc
  agg := .totalEffort
  v := ![10, 1]
  c := ![2, 1]
  v_pos := Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩
  c_pos := Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩

/-- Three agents: agent `2` with benefit `20` and unit cost `2` joins. -/
noncomputable def G3 : Params (Fin 3) where
  P := expRel
  monotone_P := expRel_monotone
  P_mem_Icc := expRel_mem_Icc
  agg := .totalEffort
  v := ![10, 1, 20]
  c := ![2, 1, 2]
  v_pos := Fin.forall_fin_succ.2 ⟨by norm_num, Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩⟩
  c_pos := Fin.forall_fin_succ.2 ⟨by norm_num, Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩⟩

-- The stand-alone cost `10 exp (-z) + 2 z` of agent `0` is minimal at `z = log 5`.
theorem standalone_zero : IsStandaloneOptimum G2 0 (Real.log 5).toNNReal := by
  intro w
  have hl : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  rw [Real.coe_toNNReal _ hl]
  change 10 * (1 - expRel (Real.log 5)) + 2 * Real.log 5 ≤ 10 * (1 - expRel w) + 2 * w
  rw [expRel_of_nonneg hl, expRel_of_nonneg w.coe_nonneg]
  have h1 : Real.exp (-(w : ℝ)) = 5⁻¹ * Real.exp (Real.log 5 - w) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 5), ← Real.exp_neg, ← Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 5)]
    ring_nf
  have h2 : Real.exp (-Real.log 5) = 5⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
  have h3 := Real.add_one_le_exp (Real.log 5 - w)
  rw [h1, h2]
  nlinarith

-- The stand-alone cost `exp (-z) + z` of agent `1` is minimal at `z = 0`.
theorem standalone_one : IsStandaloneOptimum G2 1 0 := by
  intro w
  change 1 * (1 - expRel 0) + 1 * 0 ≤ 1 * (1 - expRel w) + 1 * w
  rw [expRel_of_nonneg le_rfl, expRel_of_nonneg w.coe_nonneg]
  have := Real.add_one_le_exp (-(w : ℝ))
  simp only [neg_zero, Real.exp_zero]
  linarith

theorem xbar_spec : ∀ i, IsStandaloneOptimum G2 i (![(Real.log 5).toNNReal, 0] i) :=
  Fin.forall_fin_two.2 ⟨standalone_zero, standalone_one⟩

theorem sup'_xbar :
    univ.sup' univ_nonempty ![(Real.log 5).toNNReal, 0] = (Real.log 5).toNNReal :=
  le_antisymm (sup'_le _ _ fun b _ => by fin_cases b <;> simp)
    (le_sup' (f := ![(Real.log 5).toNNReal, 0]) (mem_univ (0 : Fin 2)))

-- Agent `0` alone has the largest benefit-cost ratio, so it alone provides all the effort.
theorem isNash_G2 : (game G2).IsNash (Pi.single 0 (Real.log 5).toNNReal) := by
  rw [isNash_iff_eq_single rfl strictConcaveOn_expRel differentiableOn_expRel xbar_spec
    (k := 0) (Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => by norm_num [G2]⟩),
    sup'_xbar]

-- Clause (3): the active agent `0` has the higher unit cost.
example : 0 < (Pi.single 0 (Real.log 5).toNNReal : Fin 2 → ℝ≥0) 0 ∧ G2.c 1 < G2.c 0 :=
  ⟨by simp [Real.log_pos (by norm_num : (1 : ℝ) < 5)], by norm_num [G2]⟩

-- The non-strict half of clause (2) at this equilibrium, for any socially optimal profile.
example {y : Fin 2 → ℝ≥0} (hy : IsSocialOptimum G2 y) :
    ∑ i, (Pi.single 0 (Real.log 5).toNNReal : Fin 2 → ℝ≥0) i ≤ ∑ i, y i :=
  (sum_le_sum_of_isNash_of_isSocialOptimum rfl strictConcaveOn_expRel differentiableOn_expRel
    isNash_G2 hy).1

-- Clause (4): adding agent `2` cannot lower equilibrium reliability under total effort.
example {x' : Fin 3 → ℝ≥0} (hx' : (game G3).IsNash x') :
    G2.P (G2.agg.eval fun i => ((Pi.single 0 (Real.log 5).toNNReal : Fin 2 → ℝ≥0) i : ℝ)) ≤
      G3.P (G3.agg.eval fun i => (x' i : ℝ)) :=
  reliability_le_of_embedding_totalEffort Fin.castSuccEmb rfl rfl rfl
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    strictConcaveOn_expRel differentiableOn_expRel isNash_G2 hx'

end DomainsTest.Economics.Externalities.VarianTotalEffort
