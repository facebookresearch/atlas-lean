/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Diagnostics.PhenotypeLikelihoodRatio
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Likelihood ratio and phenotype score tests

Two-disease ontology examples cover direct, ancestor, child, and unmatched terms.
Numeric corollaries exercise exact Bayes updating, independent observations,
disease-mixture likelihoods, and the dependent-observation witness.
-/

namespace DomainsTest.Biology.Diagnostics.PhenotypeLikelihoodRatio

open MeasureTheory ProbabilityTheory Set
open WantedExt.Biology.PhenotypeLikelihoodRatioWanted

private def child (h : Fin 4) : Finset (Fin 4) := if h = 0 then {1, 2} else ∅
private def anc (j : Fin 4) : Set (Fin 4) := {h | j ∈ child h}
private def annot (d : Fin 2) : Finset (Fin 4) := if d = 0 then {0} else {1, 2}
private noncomputable def recorded (d : Fin 2) (h : Fin 4) : Option ℝ :=
  if d = 0 then none else some (if h = 1 then 1 / 2 else 3 / 4)
private noncomputable def numerator (d : Fin 2) (h : Fin 4) : ℝ :=
  if d = 0 then
    if h = 0 then 1 else if h = 1 ∨ h = 2 then 1 / 2 else 1 / 4
  else if h = 1 then 1 / 2 else if h = 3 then 1 / 4 else 3 / 4

private theorem edge_iff (h j : Fin 4) : j ∈ child h ↔ h = 0 ∧ (j = 1 ∨ j = 2) := by
  by_cases hh : h = 0 <;> simp [child, hh]

private theorem transGen_iff (h j : Fin 4) :
    Relation.TransGen (fun u v => v ∈ child u) h j ↔ j ∈ child h := by
  constructor
  · intro hp
    induction hp with
    | single he => exact he
    | tail hp he ih =>
      obtain ⟨_, hj⟩ := (edge_iff _ _).mp ih
      obtain ⟨hj0, _⟩ := (edge_iff _ _).mp he
      norm_num [hj0] at hj
  · exact fun he => Relation.TransGen.single he

private theorem ancestor_relation (h j : Fin 4) :
    h ∈ anc j ↔ Relation.TransGen (fun u v => v ∈ child u) h j :=
  (transGen_iff h j).symm

private theorem acyclic (h : Fin 4) :
    ¬ Relation.TransGen (fun u v => v ∈ child u) h h := by
  rw [transGen_iff, edge_iff]
  rintro ⟨rfl, hh⟩
  norm_num at hh

private theorem frequency_bounds (d : Fin 2) (_hd : d ∈ Finset.univ) (h : Fin 4) :
    frequency (recorded d) h ∈ Icc (0 : ℝ) 1 := by
  fin_cases d <;> fin_cases h <;> norm_num [frequency, recorded]

private theorem numerator_bounds (d : Fin 2) (_hd : d ∈ Finset.univ) (h : Fin 4) :
    numerator d h ∈ Icc (0 : ℝ) 1 := by
  fin_cases d <;> fin_cases h <;> norm_num [numerator]

private theorem direct (d : Fin 2) (_hd : d ∈ Finset.univ) (h : Fin 4)
    (hh : h ∈ annot d) : numerator d h = frequency (recorded d) h := by
  fin_cases d <;> fin_cases h <;> norm_num [annot, numerator, frequency, recorded] at *

private theorem maximum_pair (hs : ({1, 2} : Finset (Fin 4)).Nonempty) :
    maximumFrequency {1, 2} (recorded 1) hs = 3 / 4 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> norm_num [frequency, recorded]
  · exact le_trans (by norm_num [frequency, recorded] :
      (3 / 4 : ℝ) ≤ frequency (recorded 1) 2)
      (Finset.le_sup' (frequency (recorded 1)) (by simp))

private theorem descendants_eq (d : Fin 2) (h : Fin 4) :
    descendants (annot d) anc h = if d = 0 then ∅ else if h = 0 then {1, 2} else ∅ := by
  classical
  fin_cases d <;> fin_cases h <;> ext j <;> fin_cases j <;>
    norm_num [descendants, annot, anc, child]

private theorem parents_eq (d : Fin 2) (h : Fin 4) :
    parents (annot d) child h = if d = 0 ∧ (h = 1 ∨ h = 2) then {0} else ∅ := by
  fin_cases d <;> fin_cases h <;> ext j <;> fin_cases j <;>
    norm_num [parents, annot, child]

private theorem ancestor (d : Fin 2) (_hd : d ∈ Finset.univ) (h : Fin 4)
    (hh : h ∉ annot d) (hs : (descendants (annot d) anc h).Nonempty) :
    numerator d h = maximumFrequency (descendants (annot d) anc h) (recorded d) hs := by
  simp only [descendants_eq] at hs ⊢
  fin_cases d <;> fin_cases h <;> norm_num [annot, numerator] at *
  exact (maximum_pair (by decide)).symm

private theorem partial_child (d : Fin 2) (_hd : d ∈ Finset.univ) (h : Fin 4)
    (hh : h ∉ annot d) (he : descendants (annot d) anc h = ∅)
    (hs : (parents (annot d) child h).Nonempty) :
    ∃ j ∈ parents (annot d) child h,
      numerator d h = ((child j).card : ℝ)⁻¹ *
        maximumFrequency (parents (annot d) child h) (recorded d) hs := by
  simp only [parents_eq] at hs ⊢
  fin_cases d <;> fin_cases h <;>
    norm_num [annot, numerator, maximumFrequency, frequency, recorded, child] at *

private theorem background_positive (h : Fin 4) :
    0 < background Finset.univ numerator h := by
  fin_cases h <;> norm_num [background, Fin.sum_univ_two, numerator]

example : numerator 0 0 = 1 ∧ numerator 1 0 = 3 / 4 ∧
    numerator 0 1 = 1 / 2 ∧ numerator 0 3 = 1 / 4 ∧
    background Finset.univ numerator 0 = 7 / 8 ∧
    background ({1} : Finset (Fin 2)) numerator 0 = 3 / 4 ∧
    0 < (child 0).card ∧ numerator 0 0 / background Finset.univ numerator 0 = 8 / 7 := by
  classical
  have h := (likelihoodRatio_posttest_and_phenotype_scores
    (Ω := Fin 4) (ι := Fin 2) (H := Fin 4) (C := Fin 2)).2.2.2.1
    Finset.univ annot anc child recorded numerator ancestor_relation acyclic
    frequency_bounds numerator_bounds direct ancestor partial_child
  have hd := (h.1 0 (by simp) 0 (by simp [annot])).1 (by simp [recorded])
  have ha := h.2.1 1 (by simp) 0 (by simp [annot])
    (by simp [descendants_eq])
  have hc := h.2.2.1 0 (by simp) 1 (by simp [annot])
    (by simp [descendants_eq]) (by simp [parents_eq])
  have hb := h.2.2.2.1 0 (by simp) 0
  have hratio := (h.1 0 (by simp) 0 (by simp [annot])).2
    (background Finset.univ numerator 0)
  obtain ⟨j, hj, hcard, hc⟩ := hc
  have hj0 : j = 0 := (Finset.mem_filter.mp hj).1 |> Finset.mem_singleton.mp
  subst j
  have hcval := hc (1 : ℝ)
  norm_num [parents_eq, maximumFrequency, frequency, recorded, child] at hcval
  have hother : background ({1} : Finset (Fin 2)) numerator 0 = 3 / 4 := by
    norm_num [background, numerator]
  have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  norm_num [he, hother, hd] at hb
  have hbg : background Finset.univ numerator 0 = 7 / 8 := by linarith
  refine ⟨hd, ?_, hcval, by norm_num [numerator], hbg, hother, hcard, ?_⟩
  · obtain ⟨j, hj, he, hmax⟩ := ha
    rcases (Finset.mem_filter.mp hj).1 with hj
    simp only [annot, show (1 : Fin 2) ≠ 0 by decide, ite_false,
      Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · norm_num [frequency, recorded] at he hmax
      have hm := hmax 2 (by simp [descendants_eq])
      norm_num [frequency, recorded] at hm
      linarith
    · simpa [frequency, recorded] using he
  · norm_num [frequency, recorded, hbg] at hratio
    simpa only [hbg] using hratio

example : rankingScore (1 / 2) (numerator 0 0 * numerator 0 2)
    (background Finset.univ numerator 0 * background Finset.univ numerator 2) ∈
      Icc (0 : ℝ) 1 ∧
    rankingScore (1 / 2) (numerator 0 0 * numerator 0 2)
      (background Finset.univ numerator 0 * background Finset.univ numerator 2) = 32 / 67 ∧
    (numerator 0 0 / background Finset.univ numerator 0) *
      (numerator 0 2 / background Finset.univ numerator 2) = 32 / 35 := by
  classical
  have h := (likelihoodRatio_posttest_and_phenotype_scores
    (Ω := Fin 4) (ι := Fin 2) (H := Fin 4) (C := Fin 2)).2.2.2.1
    Finset.univ annot anc child recorded numerator ancestor_relation acyclic
    frequency_bounds numerator_bounds direct ancestor partial_child
  have hr := h.2.2.2.2 Finset.univ (fun i : Fin 2 => if i = 0 then 0 else 2) 0 (by simp)
    (1 / 2) (by norm_num) (fun _ _ => background_positive _)
  refine ⟨?_, ?_, ?_⟩
  · simpa [Fin.prod_univ_two] using hr.2.1
  · have hformula := hr.1
    norm_num [Fin.prod_univ_two, background, Fin.sum_univ_two, numerator] at hformula
    convert hformula using 1; norm_num [background, Fin.sum_univ_two, numerator]
  · have hc := hr.2.2 0 (by simp)
    norm_num [Fin.prod_univ_two, background, Fin.sum_univ_two, numerator] at hc ⊢

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D A : Set Ω) (hD : MeasurableSet D) (hA : MeasurableSet A)
    (hp : μ.real D = 1 / 2) (ha : conditionalProbability μ A D = 3 / 4)
    (hb : conditionalProbability μ A Dᶜ = 1 / 4) (ht : 0 < μ.real A) :
    conditionalProbability μ D A = 3 / 4 ∧ likelihoodRatio μ D A = 3 ∧
    likelihoodRatio μ D A = conditionalProbability μ A D /
      (1 - conditionalProbability μ Aᶜ Dᶜ) ∧
    μ.real D * likelihoodRatio μ D A /
      ((1 - μ.real D) + μ.real D * likelihoodRatio μ D A) = 3 / 4 ∧
    conditionalProbability μ D A / (1 - conditionalProbability μ D A) = 3 := by
  have h := (likelihoodRatio_posttest_and_phenotype_scores
    (Ω := Ω) (ι := Fin 2) (H := Fin 4) (C := Fin 2)).1 μ D A hD hA
  have hc : 0 < μ.real Dᶜ := by rw [probReal_compl_eq_one_sub hD, hp]; norm_num
  have hu := h.2.2 (by rw [hb]; norm_num) ht
  have hpost := hu.1
  norm_num [hp, ha, hb, rankingScore,
    MathlibExt.Biology.Diagnostics.BinaryObservation.ppv] at hpost
  have hlr := h.1
  norm_num [ha, hb] at hlr
  refine ⟨hpost, hlr, h.2.1 hc, ?_, ?_⟩
  · rw [← hu.2.1]
    exact hpost
  · have hodds := hu.2.2
    norm_num [hp, hlr] at hodds
    exact hodds

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Set Ω) (x : Fin 2 → Set Ω) (hD : MeasurableSet D)
    (hx : ∀ i, MeasurableSet (x i)) (hp : μ.real D = 1 / 2)
    (hiD : iIndepSet x μ[|D]) (hiC : iIndepSet x μ[|Dᶜ])
    (ha0 : conditionalProbability μ (x 0) D = 3 / 4)
    (ha1 : conditionalProbability μ (x 1) D = 1 / 2)
    (hb0 : conditionalProbability μ (x 0) Dᶜ = 1 / 4)
    (hb1 : conditionalProbability μ (x 1) Dᶜ = 1 / 3)
    (ht : 0 < μ.real (x 0 ∩ x 1)) :
    conditionalProbability μ (x 0 ∩ x 1) D = 3 / 8 ∧
    conditionalProbability μ (x 0 ∩ x 1) Dᶜ = 1 / 12 ∧
    likelihoodRatio μ D (x 0 ∩ x 1) = 9 / 2 ∧
    conditionalProbability μ D (x 0 ∩ x 1) = 9 / 11 := by
  have he : (⋂ i ∈ (Finset.univ : Finset (Fin 2)), x i) = x 0 ∩ x 1 := by
    ext ω
    simp [Fin.forall_fin_two]
  have h := (likelihoodRatio_posttest_and_phenotype_scores
    (Ω := Ω) (ι := Fin 2) (H := Fin 4) (C := Fin 2)).2.1 μ D x
    Finset.univ hD (fun i _ => hx i) (hiD.precomp Subtype.val_injective)
    (hiC.precomp Subtype.val_injective)
  rw [he] at h
  norm_num [Fin.prod_univ_two, ha0, ha1, hb0, hb1] at h
  have ha := h.1
  have hb := h.2.1
  refine ⟨ha, hb, ?_, ?_⟩
  · have h0 : likelihoodRatio μ D (x 0) = 3 := by norm_num [likelihoodRatio, ha0, hb0]
    have h1 : likelihoodRatio μ D (x 1) = 3 / 2 := by norm_num [likelihoodRatio, ha1, hb1]
    have hlr := h.2.2
    norm_num [h0, h1] at hlr
    exact hlr
  · have hbpos : 0 < conditionalProbability μ (x 0 ∩ x 1) Dᶜ := by
      rw [hb]
      norm_num
    have hr := ((likelihoodRatio_posttest_and_phenotype_scores
      (Ω := Ω) (ι := Fin 2) (H := Fin 4) (C := Fin 2)).1
      μ D (x 0 ∩ x 1) hD ((hx 0).inter (hx 1))).2.2 hbpos ht
    norm_num [hp, ha, hb, rankingScore,
      MathlibExt.Biology.Diagnostics.BinaryObservation.ppv] at hr
    exact hr.1

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (label : Ω → Fin 3) (A : Set Ω)
    (hl : ∀ e, MeasurableSet {ω | label ω = e}) (hA : MeasurableSet A)
    (hc : 0 < μ.real {ω | label ω ≠ 0})
    (ha1 : conditionalProbability μ A {ω | label ω = 1} = 3 / 4)
    (ha2 : conditionalProbability μ A {ω | label ω = 2} = 1 / 4)
    (hw1 : conditionalProbability μ {ω | label ω = 1} {ω | label ω ≠ 0} = 1 / 3)
    (hw2 : conditionalProbability μ {ω | label ω = 2} {ω | label ω ≠ 0} = 2 / 3) :
    conditionalProbability μ A {ω | label ω ≠ 0} = 5 / 12 := by
  have h := (likelihoodRatio_posttest_and_phenotype_scores
    (Ω := Ω) (ι := Fin 2) (H := Unit) (C := Fin 3)).2.2.1 μ Finset.univ
    label (fun _ => A) 0 (by simp) (fun e _ => hl e) (by simp) (fun _ => hA) hc ()
  have he : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  norm_num [he, ha1, ha2, hw1, hw2] at h
  exact h

example : ∃ (ν : Measure (Fin 4)) (D A : Set (Fin 4)), IsProbabilityMeasure ν ∧
    MeasurableSet D ∧ MeasurableSet A ∧ ν.real D = 1 / 2 ∧ 0 < ν.real A ∧
    conditionalProbability ν A D = 3 / 4 ∧ conditionalProbability ν A Dᶜ = 1 / 4 ∧
    conditionalProbability ν D (A ∩ A) = 3 / 4 ∧
    ¬ iIndepSet (fun _ : Fin 2 => A) ν[|D] ∧
    ¬ iIndepSet (fun _ : Fin 2 => A) ν[|Dᶜ] ∧
    rankingScore (ν.real D) ((3 / 4) ^ 2) ((1 / 4) ^ 2) -
      conditionalProbability ν D (A ∩ A) = 3 / 20 ∧
    rankingScore (ν.real D) ((3 / 4) ^ 2) (((3 / 4 + 1 / 4) / 2) ^ 2) -
      conditionalProbability ν D (A ∩ A) = -3 / 52 ∧
    rankingScore (ν.real D) ((3 / 4) ^ 2) ((1 / 4) ^ 2) -
      conditionalProbability ν D (A ∩ A) ≠ 0 ∧
    rankingScore (ν.real D) ((3 / 4) ^ 2) (((3 / 4 + 1 / 4) / 2) ^ 2) -
      conditionalProbability ν D (A ∩ A) ≠ 0 := by
  obtain ⟨ν, hν, D, A, hD, hA, hp, ht, ha, hb, hpost, hiD, hiC, h1, h2, hn1, hn2⟩ :=
    (likelihoodRatio_posttest_and_phenotype_scores
      (Ω := Fin 4) (ι := Fin 2) (H := Fin 4) (C := Fin 2)).2.2.2.2
  refine ⟨ν, D, A, hν, hD, hA, hp, ht, ha, hb, hpost, hiD, hiC, ?_, ?_,
    sub_ne_zero.mpr hn1, sub_ne_zero.mpr hn2⟩
  · rw [h1, hpost]
    norm_num
  · rw [h2, hpost]
    norm_num

end DomainsTest.Biology.Diagnostics.PhenotypeLikelihoodRatio
