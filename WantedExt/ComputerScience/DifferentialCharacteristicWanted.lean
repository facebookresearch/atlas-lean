/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.SymmetricKey.DifferentialTransition
public import Mathlib.Probability.Independence.Basic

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
theorem_wanted differentialTransition_characteristic :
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

end Cslib.Crypto.SymmetricKey
