/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.HaploidParasiteRelatedness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for the expected IBD relatedness of haploid parasite genealogies

Concrete single-locus models built from founders: a cross, a meiosis, selfing (a parent crossed
with itself) and the convention for a meiosis with `y₁ = y₂`; the six balanced patterns; the
genome-wide IBD fraction with no loci, with completely linked loci and with independent loci,
so that the hypothesis of `expectedIBDFraction_eq_ibd` is satisfiable; and relationships of the
source's pedigree that the stating theorem does not list.
-/

@[expose] public section

namespace MathlibExtTest.Biology.Epidemiology.HaploidParasiteRelatedness

open Finset MathlibExt.Biology.Epidemiology.HaploidParasiteRelatedness
open MathlibExt.Biology.Epidemiology.HaploidParasiteRelatedness.LocusModel

/-- Distinct founders share nothing IBD; a founder is IBD with itself. -/
example : (founders (Fin 3)).ibd 0 1 = 0 ∧ (founders (Fin 3)).ibd 2 2 = 1 := by
  simp [ibd_founders]

/-- The progeny of two unrelated founders is IBD with each parent with probability `1/2`, and
the two parents stay unrelated. -/
example : ((founders (Fin 3)).cross 2 0 1).ibd 0 2 = 1 / 2 ∧
    ((founders (Fin 3)).cross 2 0 1).ibd 2 1 = 1 / 2 ∧
    ((founders (Fin 3)).cross 2 0 1).ibd 0 1 = 0 := by
  simp [ibd_cross, ibd_founders]

/-- Selfing: the progeny of a parasite crossed with itself carries its copy. -/
example : ((founders (Fin 2)).cross 1 0 0).ibd 0 1 = 1 := by
  simp [ibd_cross, ibd_founders]

/-- Two products of one meiosis of unrelated founders: `1/3` with each other, `1/2` with each
parent. -/
example : ((founders (Fin 4)).meiosis 2 3 0 1).ibd 2 3 = 1 / 3 ∧
    ((founders (Fin 4)).meiosis 2 3 0 1).ibd 0 2 = 1 / 2 ∧
    ((founders (Fin 4)).meiosis 2 3 0 1).ibd 3 1 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [ibd_meiosis _ (by decide)] <;> simp [ibd_founders]

/-- Selfing in a meiosis: both products carry the one parent's copy. -/
example : ((founders (Fin 3)).meiosis 1 2 0 0).ibd 1 2 = 1 := by
  rw [ibd_meiosis _ (by decide)]
  simp [ibd_founders]
  norm_num

/-- With `y₁ = y₂` the parasite carries the copy of product `1`, which is still a fair choice
between the parents. -/
example : ((founders (Fin 3)).meiosis 2 2 0 1).ibd 0 2 = 1 / 2 := by
  rw [ibd_meiosis_snd _ (by decide) (by decide), ibd_self, ibd_founders]
  norm_num

/-- There are six balanced patterns, and products `0` and `3` agree in two of them. -/
example : Fintype.card Tetrad = 6 ∧
    (#{t : Tetrad | ((0 : Fin 4) ∈ t.1 ↔ (3 : Fin 4) ∈ t.1)} : ℝ) / Fintype.card Tetrad =
      1 / 3 :=
  ⟨card_tetrad, tetrad_same_copy (by decide)⟩

/-- With no loci the expected IBD fraction is `0` by the convention `x / 0 = 0`. -/
example : expectedIBDFraction (L := 0) (fun (_ : Unit) _ => (id : Fin 2 → Fin 2)) 0 0 = 0 := by
  simp [expectedIBDFraction]

/-- Completely linked loci, every locus taking the same outcome, satisfy the hypothesis of
`expectedIBDFraction_eq_ibd`: the expected IBD fraction of a parent and its progeny is `1/2`. -/
example :
    expectedIBDFraction (L := 3)
      (fun (g : ((founders (Fin 3)).cross 2 0 1).Outcome) (_ : Fin 3) =>
        ((founders (Fin 3)).cross 2 0 1).label g) 0 2 = 1 / 2 := by
  rw [expectedIBDFraction_eq_ibd _ (by decide) (fun _ g => g) (fun _ _ => rfl)]
  simp [ibd_cross, ibd_founders]

/-- Two independent loci, each taking one coordinate of a pair of outcomes, satisfy the
hypothesis of `expectedIBDFraction_eq_ibd`: the expected IBD fraction of two meiotic siblings is
`1/3`. -/
example (M : LocusModel (Fin 4) (Fin 4)) (hM : M = (founders (Fin 4)).meiosis 2 3 0 1) :
    expectedIBDFraction (L := 2)
      (fun (g : M.Outcome × M.Outcome) (l : Fin 2) => M.label (if l = 0 then g.1 else g.2))
      2 3 = 1 / 3 := by
  refine (expectedIBDFraction_eq_ibd M (L := 2) two_ne_zero
    (fun l (g : M.Outcome × M.Outcome) => if l = 0 then g.1 else g.2) ?_ 2 3).trans ?_
  · intro l F
    rw [Fintype.sum_prod_type, Fintype.card_prod]
    have hc : (0 : ℝ) < Fintype.card M.Outcome := by exact_mod_cast Fintype.card_pos
    by_cases hl : l = 0
    · simp only [hl, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      rw [← Finset.mul_sum]
      field_simp
    · simp only [hl, ite_false]
      rw [Finset.sum_comm]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      rw [← Finset.mul_sum]
      field_simp
  · subst hM
    rw [ibd_meiosis _ (by decide)]
    simp [ibd_founders]

/-- More pairs of the source's pedigree: the other half-sibling and half-avuncular pairs, the
parent–child pairs through outcrosses, and an unrelated pair. -/
example (s : F1Siblings) : (pedigree s).ibd .F11 .A11 = 1 / 4 ∧
    (pedigree s).ibd .A11 .F22 = 1 / 8 ∧ (pedigree s).ibd .F21 .F31 = 1 / 2 ∧
    (pedigree s).ibd .P2 .F12 = 1 / 2 ∧ (pedigree s).ibd .P3 .F21 = 0 := by
  cases s <;> simp [pedigree, ibd_cross, ibd_meiosis, ibd_founders] <;> norm_num

end MathlibExtTest.Biology.Epidemiology.HaploidParasiteRelatedness
