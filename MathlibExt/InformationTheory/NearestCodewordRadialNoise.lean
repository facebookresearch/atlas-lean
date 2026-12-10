/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp

/-!
# Nearest-codeword decoding under radial noise

For a finite message type with a uniform prior, a binary encoder, independent noise whose
mass depends only on Hamming weight, and a deterministic nearest-codeword decoder, the
joint masses at a received word are constant over the nearest messages. On a positive-mass
nearest-message event this gives the reciprocal tie-size success probability. The two-way
case gives a half-error identity on each noise-weight slice, including zero-mass slices.

## References

* ATLAS, *Nearest-codeword decoding under radial noise*, Proof sketch (the tie identity).
* Carlos Aguilar-Melchor, Olivier Blazy, Jean-Christophe Deneuville, Philippe Gaborit and
  Gilles Zémor, *Efficient Encryption From Random Quasi-Cyclic Codes*, IEEE Transactions on
  Information Theory 64(5) (2018), 3927–3943, §II-C, “Difficult problems for cryptography”
  (background on fixed-weight Hamming errors), https://doi.org/10.1109/TIT.2018.2804444.
* C. E. Shannon, *A Mathematical Theory of Communication*, Bell System Technical Journal
  27(3) (1948), 379–423, Part II, §11, “Representation of a Noisy Discrete Channel”
  (background on discrete noisy channels), https://doi.org/10.1002/j.1538-7305.1948.tb01338.x.
-/

open scoped BigOperators ENNReal

namespace MathlibExt.InformationTheory

/-- **Exact success probability for nearest-codeword ties under radial noise.** Let `μ` be a
uniform PMF on a finite message type, `E` a binary encoder of length `n`, and `N` an independent
noise PMF constant on each Hamming-weight class. The joint law `P` sends a sampled message `m`
and noise `z` to `(m, E m + z)`. Let `T y` contain all messages at minimum Hamming distance
from `y`, and let the deterministic decoder `D` always select one of them. Then:

* At each `y`, all messages in `T y` have equal joint mass with `y`.
* Conditional on receiving `y` with the transmitted message in `T y`, if the event has positive
  probability, the success probability is $1/|T(y)|$. This counts messages, even if several
  have the same encoding.
* At every noise weight `w`, the joint probability of an error, a two-way tie containing the
  transmitted message, and weight `w` is half the joint probability of that tie event and
  weight `w`. This includes weight slices of zero mass.
* If the transmitted message is not in `T y`, the decoder errs.

Source: the Proof sketch of the ATLAS page *Nearest-codeword decoding under radial noise*.
For model background only, see Aguilar-Melchor et al. (2018), §II-C, on fixed-weight Hamming
errors, and Shannon (1948), Part II, §11, on discrete noisy channels. -/
public theorem nearest_codeword_success_of_radial_noise {M : Type*} [Fintype M] [DecidableEq M]
    {n : ℕ} (E : M → Fin n → ZMod 2) (μ : PMF M) (hμ : ∀ m m', μ m = μ m')
    (N : PMF (Fin n → ZMod 2))
    (hN : ∀ z z', hammingNorm z = hammingNorm z' → N z = N z')
    (D : (Fin n → ZMod 2) → M)
    (hD : ∀ y m, hammingDist (E (D y)) y ≤ hammingDist (E m) y) :
    let T : (Fin n → ZMod 2) → Finset M := fun y =>
      Finset.univ.filter fun m => ∀ m', hammingDist (E m) y ≤ hammingDist (E m') y
    let P := μ.bind fun m => N.map fun z => (m, E m + z)
    let A := fun (w : ℕ) y =>
      if (T y).card = 2 then (T y).filter fun m => hammingNorm (y - E m) = w else ∅
    (∀ y m m', m ∈ T y → m' ∈ T y → P (m, y) = P (m', y)) ∧
    (∀ y, 0 < (∑ m ∈ T y, (P (m, y)).toReal) →
      (P (D y, y)).toReal / (∑ m ∈ T y, (P (m, y)).toReal) = 1 / ((T y).card : ℝ)) ∧
    (∀ w, (∑ y, ∑ m ∈ (A w y).erase (D y), (P (m, y)).toReal) =
      (∑ y, ∑ m ∈ A w y, (P (m, y)).toReal) / 2) ∧
    (∀ y m, m ∉ T y → D y ≠ m) := by
  intro T P A
  have hmem {y m} : m ∈ T y ↔ ∀ m', hammingDist (E m) y ≤ hammingDist (E m') y := by
    simp [T]
  have hdecode (y) : D y ∈ T y := hmem.mpr (hD y)
  have hweight {y m m'} (hm : m ∈ T y) (hm' : m' ∈ T y) :
      hammingNorm (y - E m) = hammingNorm (y - E m') := by
    simpa only [hammingDist_eq_hammingNorm, sub_eq_add_neg, add_comm] using
      le_antisymm (hmem.mp hm m') (hmem.mp hm' m)
  have hatom (m y) : P (m, y) = μ m * N (y - E m) := by
    dsimp only [P]
    rw [PMF.bind_apply, tsum_eq_single m]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single (y - E m)]
      · simp [add_comm (E m)]
      · intro z hz
        have hy : y ≠ E m + z := by
          intro heq
          apply hz
          rw [heq, add_comm, add_sub_cancel_right]
        simp [hy]
    · intro m' hm'
      simp [PMF.map_apply, Ne.symm hm']
  have hequal (y m m') (hm : m ∈ T y) (hm' : m' ∈ T y) : P (m, y) = P (m', y) := by
    rw [hatom, hatom, hμ m m', hN _ _ (hweight hm hm')]
  have hsum (y) (s : Finset M) (hs : s ⊆ T y) :
      (∑ m ∈ s, (P (m, y)).toReal) = (s.card : ℝ) * (P (D y, y)).toReal := by
    calc
      (∑ m ∈ s, (P (m, y)).toReal) = ∑ _m ∈ s, (P (D y, y)).toReal :=
        Finset.sum_congr rfl fun m hm =>
          congrArg ENNReal.toReal (hequal y m (D y) (hs hm) (hdecode y))
      _ = _ := by simp
  refine ⟨hequal, ?_, ?_, ?_⟩
  · intro y hy
    have hsum_y := hsum y (T y) Finset.Subset.rfl
    have hc : ((T y).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr ⟨D y, hdecode y⟩)
    have hp : (P (D y, y)).toReal ≠ 0 := by
      intro hp
      rw [hsum_y, hp, mul_zero] at hy
      exact (lt_irrefl 0) hy
    rw [hsum_y]
    field_simp
  · intro w
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : (T y).card = 2 ∧ hammingNorm (y - E (D y)) = w
    · have hA : A w y = T y := by
        rw [show A w y = _ from ite_eq_left h.1, Finset.filter_eq_self]
        exact fun m hm => (hweight hm (hdecode y)).trans h.2
      rw [hA, hsum y _ (Finset.erase_subset _ _), hsum y _ Finset.Subset.rfl,
        Finset.card_erase_of_mem (hdecode y), h.1]
      norm_num
    · have hA : A w y = ∅ := by
        by_cases hc : (T y).card = 2
        · rw [show A w y = _ from ite_eq_left hc, Finset.filter_eq_empty_iff]
          exact fun m hm hw => h ⟨hc, (hweight (hdecode y) hm).trans hw⟩
        · exact ite_eq_right hc
      simp [hA]
  · intro y m hm heq
    exact hm (heq ▸ hdecode y)

end MathlibExt.InformationTheory
