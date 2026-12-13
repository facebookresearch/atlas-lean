/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.DifferentialTransition
public import Mathlib.Probability.Independence.Basic

/-!
# Differential transition probability and differential characteristics

Heys's product estimate for a cipher characteristic over its active S-box occurrences
(`differentialCharacteristicEstimate`), and the joint statement
(`differentialTransition_characteristic`): difference distribution table entries for
`n ≥ 1` with count recovery, the boundary-sequence form of a characteristic with its
adjacent-round criterion, and the independence-model product estimate: on a probability
space, if zero input difference forces zero output difference, every event `E i` is
measurable, the active transition events are mutually independent and each has its table
probability, then their intersection has the product probability.

Source: Howard M. Heys, *A Tutorial on Linear and Differential Cryptanalysis*,
Cryptologia 26(3):189–221 (2002), §§4.1–4.3.
https://www.engr.mun.ca/~howard/PAPERS/ldc_tutorial.pdf
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Cslib.Crypto.SymmetricKey

/-- Heys's characteristic probability estimate: multiply the difference-distribution entries
of the active S-box occurrences, indexed across all rounds by the finite type `ι`.
An occurrence is active when its input difference is nonzero (Heys, §§4.2–4.3). -/
def differentialCharacteristicEstimate {ι : Type*} [Fintype ι] (n m : ι → ℕ)
    (S : (i : ι) → BitVec (n i) → BitVec (m i))
    (a : (i : ι) → BitVec (n i)) (b : (i : ι) → BitVec (m i)) : ℚ :=
  ∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), differentialTransitionProb (S i) (a i) (b i)

/-- **Differential transition probabilities and characteristics.** For `n ≥ 1`, each entry
of the difference distribution table is the number of uniformly sampled inputs producing
its XOR difference pair divided by `2^n`. Quantifying over every pair gives the entire table,
with counts recovered by multiplying its entries by `2^n`. Round difference pairs form a
characteristic exactly when they arise from a sequence of shared boundary differences;
for a nonempty round sequence this is equivalent to adjacent boundaries matching.

For a substitution–permutation network, `ι` indexes S-box occurrences across all rounds.
Inactive boxes have zero input and output difference. In a probability model whose active
transition events have the uniform-input table probabilities and are mutually independent
across boxes and rounds, the probability of their intersection is the product estimate.
Measurability and a probability measure make this independence model precise. This product
is Heys's estimate for a cipher characteristic, not an unconditional equality for the
actual distribution of uniform plaintexts and keys. Boundary compatibility alone imposes
no realizability or positivity requirement.

Source: Howard M. Heys, *A Tutorial on Linear and Differential Cryptanalysis*,
Cryptologia 26(3):189–221 (2002), §§4.1–4.3.
https://www.engr.mun.ca/~howard/PAPERS/ldc_tutorial.pdf -/
public theorem differentialTransition_characteristic :
    (∀ (n m : ℕ), 1 ≤ n → ∀ (F : BitVec n → BitVec m) (a : BitVec n) (b : BitVec m),
      differentialTransitionProb F a b =
        (Finset.univ.filter (fun x => F x ^^^ F (x ^^^ a) = b)).card / (2 : ℚ) ^ n ∧
      differentialTransitionProb F a b * (2 : ℚ) ^ n =
        (Finset.univ.filter (fun x => F x ^^^ F (x ^^^ a) = b)).card) ∧
    (∀ (r : ℕ) (w : Fin (r + 1) → ℕ)
      (d : (i : Fin r) → BitVec (w i.castSucc) × BitVec (w i.succ)),
      IsDifferentialCharacteristic d ↔
        ∃ Δ : (j : Fin (r + 1)) → BitVec (w j),
          ∀ i, d i = (Δ i.castSucc, Δ i.succ)) ∧
    (∀ (r : ℕ) (w : Fin (r + 2) → ℕ)
      (d : (i : Fin (r + 1)) → BitVec (w i.castSucc) × BitVec (w i.succ)),
      IsDifferentialCharacteristic d ↔ ∀ i : Fin r, (d i.castSucc).2 = (d i.succ).1) ∧
    (∀ (ι Ω : Type*) [Fintype ι] [MeasurableSpace Ω] (n m : ι → ℕ)
      (S : (i : ι) → BitVec (n i) → BitVec (m i))
      (a : (i : ι) → BitVec (n i)) (b : (i : ι) → BitVec (m i))
      (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ι → Set Ω),
      (∀ i, a i = 0 → b i = 0) → (∀ i, MeasurableSet (E i)) →
      iIndepSet (fun i : {i : ι // a i ≠ 0} => E i.val) μ →
      (∀ i, a i ≠ 0 → μ (E i) =
        ENNReal.ofReal (differentialTransitionProb (S i) (a i) (b i) : ℝ)) →
      μ (⋂ i ∈ Finset.univ.filter (fun i => a i ≠ 0), E i) =
        ENNReal.ofReal (differentialCharacteristicEstimate n m S a b : ℝ))
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m _ F a b
    exact ⟨rfl, (differentialTransitionProb_eq_iff F a b _).mp rfl⟩
  · intro r w d
    exact Iff.rfl
  · intro r w d
    exact isDifferentialCharacteristic_iff_adjacent d
  · intro ι Ω _ _ n m S a b μ _ E _ h_meas h_indep h_prob
    have hInter : (⋂ i ∈ Finset.univ.filter (fun i => a i ≠ 0), E i)
        = ⋂ j : { i : ι // a i ≠ 0 }, E j.val := by
      ext x
      simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h j
        exact h j.val j.property
      · intro h i hi
        exact h ⟨i, hi⟩
    have hmeas : μ (⋂ j : { i : ι // a i ≠ 0 }, E j.val)
        = ∏ j : { i : ι // a i ≠ 0 }, μ (E j.val) := by
      have hbi := h_indep.meas_biInter (Finset.univ : Finset { i : ι // a i ≠ 0 })
      have huniv : (⋂ i ∈ (Finset.univ : Finset { i : ι // a i ≠ 0 }), (fun j => E j.val) i)
          = ⋂ j : { i : ι // a i ≠ 0 }, E j.val := by
        ext x
        simp
      rw [huniv] at hbi
      exact hbi
    have hprod : (∏ j : { i : ι // a i ≠ 0 }, μ (E j.val))
        = ∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), μ (E i) :=
      (Finset.prod_subtype (Finset.univ.filter (fun i => a i ≠ 0)) (fun i => by simp)
        (fun i => μ (E i))).symm
    have hfactor : (∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), μ (E i))
        = ∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0),
          ENNReal.ofReal ((differentialTransitionProb (S i) (a i) (b i) : ℚ) : ℝ) :=
      Finset.prod_congr rfl (fun i hi => h_prob i (Finset.mem_filter.mp hi).2)
    have hnonneg : ∀ i ∈ Finset.univ.filter (fun i => a i ≠ 0),
        0 ≤ ((differentialTransitionProb (S i) (a i) (b i) : ℚ) : ℝ) := by
      intro i _
      exact Rat.cast_nonneg.mpr (differentialTransitionProb_nonneg (S i) (a i) (b i))
    have hofReal : (∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0),
          ENNReal.ofReal ((differentialTransitionProb (S i) (a i) (b i) : ℚ) : ℝ))
        = ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0),
          ((differentialTransitionProb (S i) (a i) (b i) : ℚ) : ℝ)) :=
      (ENNReal.ofReal_prod_of_nonneg hnonneg).symm
    have hcast : (∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0),
          ((differentialTransitionProb (S i) (a i) (b i) : ℚ) : ℝ))
        = ((∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0),
          differentialTransitionProb (S i) (a i) (b i) : ℚ) : ℝ) :=
      (Rat.cast_prod _ _).symm
    rw [hInter, hmeas, hprod, hfactor, hofReal, hcast, differentialCharacteristicEstimate]

end Cslib.Crypto.SymmetricKey
