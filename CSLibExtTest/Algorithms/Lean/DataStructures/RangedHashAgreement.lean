/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.RangedHashAgreement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Agreement tests for incomparable views with one shared bucket. -/

namespace Cslib.Algorithms.Lean.RangedHashFunction.AgreementTests

open scoped ENNReal

private abbrev B := Fin 3
private def left : Finset B := {0, 1}
private def right : Finset B := {1, 2}
private theorem lv : (left : Set B).Nonempty := ⟨0, by decide⟩
private theorem rv : (right : Set B).Nonempty := ⟨2, by decide⟩

-- Seed b makes bucket b first. All three buckets occur in the union, so the union
-- winner is the seed. Agreement therefore has mass μ(1) even for a biased seed.
private noncomputable def family (b : B) : RangedHashFunction Unit B :=
  ofRanks (fun _ => Equiv.swap b 0)

private def same : Set B := {b | (family b left lv ()).val = (family b right rv ()).val}

private theorem prob_agree (μ : PMF B) : μ.toOuterMeasure same = μ 1 := by
  have unionPick : (fun b =>
      (family b ((left : Set B) ∪ right) (lv.mono Set.subset_union_left) ()).val) = id := by
    funext b
    apply (ofRanks_eq_iff (fun _ : Unit => Equiv.swap b 0) _ () b).mpr
    refine ⟨?_, fun y _ => ?_⟩
    · fin_cases b <;> decide
    · simp only [Equiv.swap_apply_left]; exact Fin.zero_le _
  have h := (agreement_mass family μ (fun b _ => isMonotone_ofRanks _) left right lv rv ()).1
  rw [unionPick, PMF.map_id, show left ∩ right = {1} by decide, Finset.sum_singleton] at h
  exact h

-- This probability is one third for a uniform seed, one for a seed fixed at 1, and
-- zero for a seed fixed at 2, despite all three families using the same two views.
private noncomputable def uniform : PMF B :=
  PMF.ofFintype (fun _ => (3 : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp))

example : uniform.toOuterMeasure same = (3 : ℝ≥0∞)⁻¹ := by rw [prob_agree]; rfl

example : (PMF.pure (1 : B)).toOuterMeasure same = 1 ∧
    (PMF.pure (2 : B)).toOuterMeasure same = 0 := by
  constructor <;> rw [prob_agree] <;> simp [PMF.pure_apply]

-- The pointwise statement allows infinitely many views, including repetitions, without
-- requiring independence. This example has no finite-type hypothesis on the index set.
example (f : RangedHashFunction Unit B) (h : f.IsMonotone) (V : ℕ → Set B)
    (non : ∀ t, (V t).Nonempty) (wins : ∀ t, (f (V t) (non t) ()).val = 2) :
    (f (⋃ t, V t) ((non 0).mono (Set.subset_iUnion V 0)) ()).val ∈ ⋂ t, V t :=
  (all_agree_iff_union_mem_iInter h V non ()).mp ⟨2, wins⟩

-- The monotonicity hypothesis matters. A legal choice may prefer the common bucket 1
-- in the two proper views but switch to 0 in their union.
private noncomputable def switches : RangedHashFunction Unit B := by
  classical
  exact fun V hV _ => if e : V = Set.univ then ⟨0, e.symm ▸ Set.mem_univ _⟩
    else if h : 1 ∈ V then ⟨1, h⟩ else ⟨hV.choose, hV.choose_spec⟩

example : ¬ switches.IsMonotone := by
  classical
  intro mono
  have L : (left : Set B) ≠ Set.univ := fun e =>
    (by decide : (2 : B) ∉ left) (show (2 : B) ∈ (left : Set B) by rw [e]; exact Set.mem_univ _)
  have R : (right : Set B) ≠ Set.univ := fun e =>
    (by decide : (0 : B) ∉ right) (show (0 : B) ∈ (right : Set B) by rw [e]; exact Set.mem_univ _)
  have U : (left : Set B) ∪ right = Set.univ := by ext b; fin_cases b <;> decide
  have equal : (switches left lv ()).val = (switches right rv ()).val := by
    simp [switches, L, R, show (1 : B) ∈ (left : Set B) by decide,
      show (1 : B) ∈ (right : Set B) by decide]
  have inside := (agree_iff_union_mem_inter mono lv rv ()).mp equal
  have win : (switches ((left : Set B) ∪ right) (lv.mono Set.subset_union_left) ()).val = 0 := by
    simp [switches, U]
  exact (by decide : (0 : B) ∉ right) (win ▸ inside.2)

-- Only supported seeds must be monotone: one unsupported seed deliberately switches.
example : let mix (b : B) := if b = 1 then family b else switches
    (PMF.pure (1 : B)).toOuterMeasure
      {s | (mix s left lv ()).val = (mix s right rv ()).val} = 1 := by
  intro mix
  have h := (agreement_mass mix (PMF.pure 1) (fun s hs => by
    have : s = 1 := by simpa using hs
    subst s; dsimp [mix, family]
    intro V W hv hw sub i mem
    exact isMonotone_ofRanks _ hv hw sub i mem)
    left right lv rv ()).1
  have picked : (family (1 : B) ((left : Set B) ∪ right) (lv.mono Set.subset_union_left) ()).val = 1 :=
    (ofRanks_eq_iff _ _ _ _).mpr ⟨Or.inl (by decide), fun y _ => by simp⟩
  simpa [show left ∩ right = {1} by decide, PMF.pure_map, mix, picked] using h

-- The family's law is a pushforward on whole functions, not two independent evaluations.
open scoped Classical in
example (μ : PMF B) (g : RangedHashFunction Unit B) :
    (μ.map family) g = ∑' s, if g = family s then μ s else 0 := by
  exact (rangedHashFunction_specification g family μ).2.2.1 g

end Cslib.Algorithms.Lean.RangedHashFunction.AgreementTests
