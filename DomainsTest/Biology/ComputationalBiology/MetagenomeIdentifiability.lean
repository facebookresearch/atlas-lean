/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.MetagenomeIdentifiability
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum

/-!
# Tests for read-length thresholds of metagenome identifiability

Binary letter laws with probabilities $(1/4, 3/4)$ and $(3/4, 1/4)$ and point masses exercise the
Rényi entropy of order two, the cross collision exponent with its disjoint-support convention,
and the sample law of two genomes of length one and of length two with different letter laws,
computed from the product measure directly. The repeat probability and the Cauchy–Schwarz bound
are checked on the same laws.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.MetagenomeIdentifiability

open MeasureTheory Domains.Biology.ComputationalBiology.MetagenomeIdentifiability
open MetaMathlibExt.ShotgunReads MetaMathlibExt.Words

/-- **Binary test law with probabilities one quarter and three quarters.** The law on `Fin 2`
with $p(0) = 1/4$ and $p(1) = 3/4$.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Section 2.1 (letter laws on a finite alphabet). -/
noncomputable def lawQuarter : PMF (Fin 2) :=
  PMF.ofFintype ![1 / 4, 3 / 4] (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ENNReal.div_add_div_same, show (1 : ENNReal) + 3 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num))

/-- **Binary test law with probabilities three quarters and one quarter.** The law on `Fin 2`
with $q(0) = 3/4$ and $q(1) = 1/4$.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Section 2.1 (letter laws on a finite alphabet). -/
noncomputable def lawThreeQuarters : PMF (Fin 2) :=
  PMF.ofFintype ![3 / 4, 1 / 4] (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ENNReal.div_add_div_same, show (3 : ENNReal) + 1 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num))

/-- **Real probabilities of the quarter test law.** The law `lawQuarter` gives $1/4$ to the
letter $0$ and $3/4$ to the letter $1$.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Section 2.1 (letter laws on a finite alphabet). -/
theorem lawQuarter_toReal : (lawQuarter 0).toReal = 1 / 4 ∧ (lawQuarter 1).toReal = 3 / 4 := by
  simp [lawQuarter, PMF.ofFintype_apply, ENNReal.toReal_div]

/-- **Real probabilities of the three-quarters test law.** The law `lawThreeQuarters` gives
$3/4$ to the letter $0$ and $1/4$ to the letter $1$.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Section 2.1 (letter laws on a finite alphabet). -/
theorem lawThreeQuarters_toReal :
    (lawThreeQuarters 0).toReal = 3 / 4 ∧ (lawThreeQuarters 1).toReal = 1 / 4 := by
  simp [lawThreeQuarters, PMF.ofFintype_apply, ENNReal.toReal_div]

/-! ### Rényi entropy of order two -/

/-- $H_2(1/4, 3/4) = -\log(1/16 + 9/16) = \log(8/5)$: the probabilities enter squared. -/
example : renyiTwo lawQuarter = Real.log (8 / 5) := by
  unfold renyiTwo
  rw [Fin.sum_univ_two, lawQuarter_toReal.1, lawQuarter_toReal.2, ← Real.log_inv]
  norm_num

/-- Without the squares the sum would be `1` and the entropy `0`. -/
example : renyiTwo lawQuarter ≠ 0 := by
  unfold renyiTwo
  rw [Fin.sum_univ_two, lawQuarter_toReal.1, lawQuarter_toReal.2, ← Real.log_inv]
  exact (Real.log_pos (by norm_num)).ne'

/-- A point mass has Rényi entropy `0`. -/
example : renyiTwo (PMF.pure (0 : Fin 2)) = 0 := by
  unfold renyiTwo
  simp [Fin.sum_univ_two, PMF.pure_apply]

/-! ### Cross collision exponent -/

/-- $F((1/4, 3/4), (3/4, 1/4)) = -\log(3/16 + 3/16) = \log(8/3)$. -/
example : collisionExponent lawQuarter lawThreeQuarters = Real.log (8 / 3) := by
  unfold collisionExponent
  rw [Fin.sum_univ_two, lawQuarter_toReal.1, lawQuarter_toReal.2, lawThreeQuarters_toReal.1,
    lawThreeQuarters_toReal.2, ← Real.log_inv]
  norm_num

/-- The exponent depends on the second law: against itself the quarter law gives
$\log(8/5) \ne \log(8/3)$. -/
example : collisionExponent lawQuarter lawQuarter ≠ collisionExponent lawQuarter lawThreeQuarters
    := by
  unfold collisionExponent
  rw [Fin.sum_univ_two, Fin.sum_univ_two, lawQuarter_toReal.1, lawQuarter_toReal.2,
    lawThreeQuarters_toReal.1, lawThreeQuarters_toReal.2]
  intro h
  have h' := Real.log_injOn_pos (by norm_num : (0 : ℝ) < 1 / 4 * (1 / 4) + 3 / 4 * (3 / 4))
    (by norm_num : (0 : ℝ) < 1 / 4 * (3 / 4) + 3 / 4 * (1 / 4)) (by linarith)
  norm_num at h'

/-- A law against itself gives its Rényi entropy of order two. -/
example : collisionExponent lawQuarter lawQuarter = renyiTwo lawQuarter := by
  unfold collisionExponent renyiTwo
  simp only [sq]

/-- Disjoint supports: the sum is `0` and the convention `Real.log 0 = 0` gives `0`. -/
example : collisionExponent (PMF.pure (0 : Fin 2)) (PMF.pure 1) = 0 := by
  unfold collisionExponent
  simp [Fin.sum_univ_two, PMF.pure_apply]

/-! ### The sample law -/

/-- Two genomes of length one with letter laws $(1/4, 3/4)$ and $(3/4, 1/4)$: the sample `0, 0`
has probability $1/4 \cdot 3/4 = 3/16$, computed from the product measure. A law that used the
first letter law for both genomes would give $1/16$. -/
example : (sampleLaw 1 ![lawQuarter, lawThreeQuarters]).real
    {(![![0], ![0]] : Fin 2 → Fin 1 → Fin 2)} = 3 / 16 := by
  rw [measureReal_def, sampleLaw, ← Set.univ_pi_singleton, Measure.pi_pi, Fin.prod_univ_two]
  rw [← Set.univ_pi_singleton ((![![0], ![0]] : Fin 2 → Fin 1 → Fin 2) 0),
    ← Set.univ_pi_singleton ((![![0], ![0]] : Fin 2 → Fin 1 → Fin 2) 1), Measure.pi_pi,
    Measure.pi_pi, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [ENNReal.toReal_mul, lawQuarter_toReal.1, lawThreeQuarters_toReal.1]
  norm_num

/-- The sample `0, 1` has probability $1/4 \cdot 1/4 = 1/16$; with the two letter laws
exchanged between the genomes it would be $9/16$. -/
example : (sampleLaw 1 ![lawQuarter, lawThreeQuarters]).real
    {(![![0], ![1]] : Fin 2 → Fin 1 → Fin 2)} = 1 / 16 := by
  rw [measureReal_def, sampleLaw, ← Set.univ_pi_singleton, Measure.pi_pi, Fin.prod_univ_two]
  rw [← Set.univ_pi_singleton ((![![0], ![1]] : Fin 2 → Fin 1 → Fin 2) 0),
    ← Set.univ_pi_singleton ((![![0], ![1]] : Fin 2 → Fin 1 → Fin 2) 1), Measure.pi_pi,
    Measure.pi_pi, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [ENNReal.toReal_mul, lawQuarter_toReal.1, lawThreeQuarters_toReal.2]
  norm_num

/-- The same sample through the product formula of the module. -/
example : (sampleLaw 1 ![lawQuarter, lawThreeQuarters]).real
    {(![![0], ![0]] : Fin 2 → Fin 1 → Fin 2)} ≠ 1 / 16 := by
  rw [measureReal_sampleLaw_singleton, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [lawQuarter_toReal.1, lawThreeQuarters_toReal.1]
  norm_num

/-- Two reads of length one in different genomes agree with probability
$1/4 \cdot 3/4 + 3/4 \cdot 1/4 = 3/8$. -/
example : (sampleLaw 1 ![lawQuarter, lawThreeQuarters]).real
    {X | factorAt (X 0) 1 0 (by decide) = factorAt (X 1) 1 0 (by decide)} = 3 / 8 := by
  rw [measureReal_read_eq_read (N := 1) (ℓ := 1) _ 0 1 ⟨0, by decide⟩ ⟨0, by decide⟩
    (Or.inl (by decide)), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [lawQuarter_toReal.1, lawQuarter_toReal.2, lawThreeQuarters_toReal.1,
    lawThreeQuarters_toReal.2]
  norm_num

/-- The Cauchy–Schwarz bound on the quarter laws: $\log(8/3) \ge \log(8/5)$. -/
example : (renyiTwo lawQuarter + renyiTwo lawThreeQuarters) / 2 ≤
    collisionExponent lawQuarter lawThreeQuarters := by
  refine half_add_renyiTwo_le_collisionExponent _ _ ?_
  rw [Fin.sum_univ_two, lawQuarter_toReal.1, lawQuarter_toReal.2, lawThreeQuarters_toReal.1,
    lawThreeQuarters_toReal.2]
  norm_num

/-- Two genomes of length two: the sample `01, 00` has probability
$1/4 \cdot 3/4 \cdot 3/4 \cdot 3/4 = 27/256$, every letter of a genome having that genome's law
independently of the other letters. -/
example : (sampleLaw 2 ![lawQuarter, lawThreeQuarters]).real
    {(![![0, 1], ![0, 0]] : Fin 2 → Fin 2 → Fin 2)} = 27 / 256 := by
  rw [measureReal_def, sampleLaw, ← Set.univ_pi_singleton, Measure.pi_pi, Fin.prod_univ_two]
  rw [← Set.univ_pi_singleton ((![![0, 1], ![0, 0]] : Fin 2 → Fin 2 → Fin 2) 0),
    ← Set.univ_pi_singleton ((![![0, 1], ![0, 0]] : Fin 2 → Fin 2 → Fin 2) 1), Measure.pi_pi,
    Measure.pi_pi, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, lawQuarter_toReal.1,
    lawQuarter_toReal.2, lawThreeQuarters_toReal.1]
  norm_num

end DomainsTest.Biology.ComputationalBiology.MetagenomeIdentifiability
