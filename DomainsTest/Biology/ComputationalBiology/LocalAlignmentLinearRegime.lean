/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.LocalAlignmentLinearRegime
import Mathlib.Tactic.NormNum

/-! # Local alignment on a one-letter alphabet -/

namespace DomainsTest.Biology.ComputationalBiology.LocalAlignmentLinearRegime

open MeasureTheory ProbabilityTheory Filter Topology Finset
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)
open WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

private def word (_ : ℕ ⊕ ℕ) (_ : Ω) : Unit := ()

private lemma iid : IIDLetters P (word (Ω := Ω)) := by
  refine ⟨fun _ => measurable_const, ?_, fun _ => IdentDistrib.refl measurable_const.aemeasurable⟩
  rw [iIndepFun_iff]
  intro S F hF
  have trivial (i) (hi : i ∈ S) : F i = ∅ ∨ F i = Set.univ := by
    obtain ⟨T, _, e⟩ := hF i hi
    by_cases mem : () ∈ T
    · right; rw [← e]; ext ω; simp [word, mem]
    · left; rw [← e]; ext ω; simp [word, mem]
  by_cases empty : ∃ i ∈ S, F i = ∅
  · obtain ⟨i, hi, eq⟩ := empty
    have meet : (⋂ j ∈ S, F j) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω h => by
      have := Set.mem_iInter₂.mp h i hi; simp [eq] at this
    rw [meet, measure_empty, prod_eq_zero hi (by rw [eq, measure_empty])]
  · have full (i) (hi : i ∈ S) := (trivial i hi).resolve_left (fun e => empty ⟨i, hi, e⟩)
    have meet : (⋂ j ∈ S, F j) = Set.univ := Set.eq_univ_of_forall fun ω =>
      Set.mem_iInter₂.mpr fun i hi => full i hi ▸ Set.mem_univ ω
    rw [meet, measure_univ, prod_eq_one (fun i hi => by rw [full i hi, measure_univ])]

-- The diagonal matches every letter. Injectivity of its first coordinate bounds every
-- competing alignment, even if it leaves letters unmatched.
omit [MeasurableSpace Ω] in
private lemma certainScore (n : ℕ) (ω : Ω) : globalScore 0 0 word n ω = n := by
  classical
  let _ : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  let I := window (fun _ => ()) 0 n
  have len : I.length = n := by simp [I, window]
  change sSup (alignScore 0 0 I I '' {A | IsAlignment I.length I.length A}) = n
  let D := (range n).image fun i => (i, i)
  have fit : IsAlignment I.length I.length D := by
    constructor
    · intro x hx; obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; simpa [len] using mem_range.mp hi
    · intro x hx y hy ne
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx; obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      have ij : i ≠ j := fun e => ne (e ▸ rfl)
      rcases lt_or_gt_of_ne ij with h | h <;> simp [h]
  have diag : alignScore 0 0 I I D = n := by
    have all : ∀ z ∈ D, I[z.1]? = I[z.2]? := by
      intro z hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz; rfl
    simp only [alignScore, zero_mul, sub_zero, Nat.cast_inj]; rw [filter_eq_self.mpr all]
    simp [D,
      card_image_of_injective _ (show Function.Injective (fun i : ℕ => (i, i)) from
        fun _ _ e => congrArg Prod.fst e)]
  have up : ∀ s ∈ alignScore 0 0 I I '' {A | IsAlignment I.length I.length A}, s ≤ (n : ℝ) := by
    rintro _ ⟨A, hA, rfl⟩
    have hcard := card_le_card_of_injOn Prod.fst (s := A) (t := range n)
      (fun x hx => mem_range.mpr (len ▸ (hA.1 x hx).1)) (fun x hx y hy eq => by
        by_contra ne; rcases hA.2 x hx y hy ne with h | h <;> omega)
    simp only [alignScore, zero_mul, sub_zero, Nat.cast_le]
    exact (card_le_card (filter_subset _ _)).trans (hcard.trans_eq (card_range n))
  exact le_antisymm (csSup_le ⟨_, Set.mem_image_of_mem _ fit⟩ up)
    (diag ▸ le_csSup ⟨_, up⟩ (Set.mem_image_of_mem _ fit))

private lemma growth : growthConst P 0 0 (word (Ω := Ω)) = 1 := by
  simp [growthConst, certainScore, integral_const,
    show ∀ n : ℕ, (n : ℝ) + 1 ≠ 0 by intro n; positivity]

-- Both probability limits specialize to the numerical constant 1, not an assumed limit.
example : TendstoInMeasure P (fun n ω => M 0 0 word n ω / n) atTop (fun _ => (1 : ℝ)) ∧
    TendstoInMeasure P (fun n ω => globalScore 0 0 word n ω / n) atTop (fun _ => (1 : ℝ)) := by
  simpa only [growth P] using tendstoInMeasure_localScore_div P word (iid P) 0 0 le_rfl le_rfl
    (show 0 < growthConst P 0 0 word by rw [growth]; norm_num)

-- A rectangular window: the two starts differ and the two lengths are unequal.
example : P.real {ω | (1 + (1 : ℝ) / 2) * 3 ≤ optScore 0 0
    (window (fun k => word (.inl k) ω) 2 1) (window (fun k => word (.inr k) ω) 5 3)} ≤
    Real.exp (-((1 : ℝ) / 2)^2 * 3) := by
  simpa [growth P] using prob_windowScore_ge_growth_add_le P word (iid P) 0 0 le_rfl le_rfl
    (show 0 ≤ growthConst P 0 0 word by rw [growth]; norm_num) 2 5 1 3 3 (by decide)
    (by decide) (by decide) (by decide) (1 / 2) (by norm_num)

end DomainsTest.Biology.ComputationalBiology.LocalAlignmentLinearRegime
