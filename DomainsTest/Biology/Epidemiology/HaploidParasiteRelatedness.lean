/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.HaploidParasiteRelatedness
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the expected IBD relatedness of haploid parasite genealogies

Concrete single-locus models built from founders: a cross, a meiosis, selfing (a parent crossed
with itself) and the convention for a meiosis with `y₁ = y₂`; the six balanced patterns; the
genome-wide IBD fraction with no loci and with two loci at any recombination fraction `ρ`
(completely linked for `ρ = 0`, independent for `ρ = 1/2`, and Haldane's value for loci `50` cM
apart), so that the hypothesis of `expectedIBDFraction_eq_ibd` holds for non-uniform laws; and
relationships of the source's pedigree that the stating theorem does not list.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.HaploidParasiteRelatedness

open Finset Domains.Biology.Epidemiology.HaploidParasiteRelatedness
open Domains.Biology.Epidemiology.HaploidParasiteRelatedness.LocusModel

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
example :
    expectedIBDFraction (L := 0) (PMF.pure ()) (fun _ _ => (id : Fin 2 → Fin 2)) 0 0 = 0 := by
  simp [expectedIBDFraction]

-- The single-locus model of a progeny `2` of the founders `0` and `1`.
abbrev hprCross : LocusModel (Fin 3) (Fin 3) := (founders (Fin 3)).cross 2 0 1

-- Sums over the outcomes of `hprCross`: a unit and the progeny's coin.
theorem hprCross_sum (h : hprCross.Outcome → ℝ) : ∑ ω, h ω = h ((), true) + h ((), false) := by
  have key : ∀ k : Unit × Bool → ℝ, ∑ ω, k ω = k ((), true) + k ((), false) := fun k => by
    simp [Fintype.sum_prod_type]
  exact key h

-- The weights of a two-locus law with recombination fraction `ρ`: the progeny's coins at the
-- two loci agree with probability `1 - ρ`, each coin being fair.
noncomputable def hprTwoLocusWeight (ρ : ℝ) (g : hprCross.Outcome × hprCross.Outcome) : ℝ :=
  if g.1.2 = g.2.2 then (1 - ρ) / 2 else ρ / 2

-- The weights are nonnegative for `ρ ∈ [0, 1]`.
theorem hprTwoLocusWeight_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (g : hprCross.Outcome × hprCross.Outcome) : 0 ≤ hprTwoLocusWeight ρ g := by
  unfold hprTwoLocusWeight
  split_ifs <;> linarith

-- The weights of `hprTwoLocusWeight ρ` sum to `1`.
theorem hprTwoLocusWeight_sum (ρ : ℝ) : ∑ g, hprTwoLocusWeight ρ g = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [hprCross_sum, hprTwoLocusWeight]
  norm_num
  ring

-- The two-locus law with recombination fraction `ρ ∈ [0, 1]`.
noncomputable def hprTwoLocusLaw (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    PMF (hprCross.Outcome × hprCross.Outcome) :=
  PMF.ofFintype (fun g => ENNReal.ofReal (hprTwoLocusWeight ρ g)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => hprTwoLocusWeight_nonneg h0 h1 g,
      hprTwoLocusWeight_sum, ENNReal.ofReal_one])

-- At any recombination fraction, each locus of `hprTwoLocusLaw` has the law of the outcomes of
-- `hprCross`, the hypothesis of `expectedIBDFraction_eq_ibd`.
theorem hprTwoLocusLaw_marginal {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (l : Fin 2)
    (F : hprCross.Outcome → ℝ) :
    ∑ g, ((hprTwoLocusLaw ρ h0 h1) g).toReal * F (if l = 0 then g.1 else g.2) =
      (∑ ω, F ω) / Fintype.card hprCross.Outcome := by
  have hcard : Fintype.card hprCross.Outcome = 2 := rfl
  simp only [hprTwoLocusLaw, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (hprTwoLocusWeight_nonneg h0 h1 _), hcard]
  rw [Fintype.sum_prod_type]
  fin_cases l <;> simp [hprCross_sum, hprTwoLocusWeight] <;> ring

/-- Two loci at any recombination fraction `ρ ∈ [0, 1]`, a law with real, possibly irrational,
probabilities: the expected IBD fraction of a parent and its progeny is `1/2`. -/
example {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    expectedIBDFraction (hprTwoLocusLaw ρ h0 h1)
      (fun g (l : Fin 2) => hprCross.label (if l = 0 then g.1 else g.2)) 0 2 = 1 / 2 := by
  refine (expectedIBDFraction_eq_ibd hprCross (hprTwoLocusLaw ρ h0 h1) (L := 2) two_ne_zero
    (fun l g => if l = 0 then g.1 else g.2) (hprTwoLocusLaw_marginal h0 h1) 0 2).trans ?_
  simp [ibd_cross, ibd_founders]

-- Haldane's recombination fraction for loci `50` cM apart, `(1 - e⁻¹) / 2`, lies in `[0, 1]`.
theorem hprHaldane_mem : 0 ≤ (1 - Real.exp (-1)) / 2 ∧ (1 - Real.exp (-1)) / 2 ≤ 1 := by
  have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hp : 0 < Real.exp (-1) := Real.exp_pos _
  constructor <;> linarith

/-- Haldane's map: two loci `50` cM apart recombine with probability `(1 - e⁻¹) / 2`, and the
expected IBD fraction of a parent and its progeny over the two loci is `1/2`. -/
example :
    expectedIBDFraction (hprTwoLocusLaw _ hprHaldane_mem.1 hprHaldane_mem.2)
      (fun g (l : Fin 2) => hprCross.label (if l = 0 then g.1 else g.2)) 0 2 = 1 / 2 := by
  refine (expectedIBDFraction_eq_ibd hprCross
    (hprTwoLocusLaw _ hprHaldane_mem.1 hprHaldane_mem.2) (L := 2) two_ne_zero
    (fun l g => if l = 0 then g.1 else g.2)
    (hprTwoLocusLaw_marginal hprHaldane_mem.1 hprHaldane_mem.2) 0 2).trans ?_
  simp [ibd_cross, ibd_founders]

/-- More pairs of the source's pedigree: the other half-sibling and half-avuncular pairs, the
parent–child pairs through outcrosses, and an unrelated pair. -/
example (s : F1Siblings) : (pedigree s).ibd .F11 .A11 = 1 / 4 ∧
    (pedigree s).ibd .A11 .F22 = 1 / 8 ∧ (pedigree s).ibd .F21 .F31 = 1 / 2 ∧
    (pedigree s).ibd .P2 .F12 = 1 / 2 ∧ (pedigree s).ibd .P3 .F21 = 0 := by
  cases s <;> simp [pedigree, ibd_cross, ibd_meiosis, ibd_founders] <;> norm_num

end DomainsTest.Biology.Epidemiology.HaploidParasiteRelatedness
