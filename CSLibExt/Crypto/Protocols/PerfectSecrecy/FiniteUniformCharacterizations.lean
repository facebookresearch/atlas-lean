/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Characterizations of perfect security

For a correct deterministic cipher on finite message, key, and ciphertext spaces with a
uniformly drawn key from a nonempty key space, message-independent ciphertext laws are
equivalent to equal key-fiber counts, equal probabilities of all ciphertext events, and
message–ciphertext independence for every message prior sampled independently of the key.
If the three spaces have equal cardinality, perfect security is also equivalent to the
existence of a unique key taking each message to each ciphertext. Uniformity is assumed
throughout, rather than deduced as in the full statement of Shannon's theorem.

## References

* Jonathan Katz and Yehuda Lindell, *Introduction to Modern Cryptography*, 3rd ed.,
  CRC Press, 2020, Chapter 2, Definition 2.3 and Lemma 2.5 (pp. 27–28), and
  Section 2.4, Theorem 2.12 (p. 35).
-/

public section

namespace Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme

open Cslib.Probability.PMF
open scoped ENNReal

universe u

variable {M K C : Type u}

open scoped Classical in
/-- **Characterizations of perfect security.** Let `M`, `K`, and `C` be finite types in the same
universe with `K` nonempty. Let `E k` and `D k` be deterministic encryption and decryption with
`D k (E k m) = m` for every key `k` and message `m`. For the scheme `S` with a uniform key on `K`,
the ciphertext law being the same for all messages is equivalent to each of the following:

* For every two messages `m`, `m'` and every ciphertext `c`, the number of keys taking `m` to `c`
  equals the number taking `m'` to `c`.
* For every two messages, every subset of `C` has the same probability under their ciphertext laws.
* For every message prior sampled independently of the key, the joint probability at every pair
  `(m, c)` is the product of the message and ciphertext marginal probabilities there.

If additionally `|M| = |K| = |C|`, identical ciphertext laws are equivalent to there being
exactly one key `k` with `E k m = c` for each message `m` and ciphertext `c`. Neither `M` nor `C`
is required to be nonempty for the first three equivalences.

Source: Katz and Lindell, *Introduction to Modern Cryptography*, 3rd ed., Chapter 2,
Definition 2.3 and Lemma 2.5 (pp. 27–28), and Section 2.4, Theorem 2.12 (p. 35),
specialized to deterministic encryption with uniform key generation. -/
theorem uniform_shannon_cipher_characterizations [Fintype M] [Fintype K] [Fintype C] [Nonempty K]
    (E : K → M → C) (D : K → C → M) (hcorrect : ∀ k, Function.LeftInverse (D k) (E k)) :
    let S := ofPure (uniformOfFintype K) E D hcorrect
    (S.CiphertextIndist ↔ ∀ m m' c,
        (Finset.univ.filter fun k => E k m = c).card =
          (Finset.univ.filter fun k => E k m' = c).card) ∧
    (S.CiphertextIndist ↔ ∀ m m' (s : Set C),
        (S.ciphertextDist m).toOuterMeasure s = (S.ciphertextDist m').toOuterMeasure s) ∧
    (S.CiphertextIndist ↔ ∀ (p : PMF M) (m : M) (c : C),
        S.jointDist p (m, c) = p m * S.marginalCiphertextDist p c) ∧
    (Fintype.card M = Fintype.card K → Fintype.card K = Fintype.card C →
      (S.CiphertextIndist ↔ ∀ m c, ∃! k, E k m = c)) := by
  intro S
  have hmass (m : M) (c : C) : S.ciphertextDist m c =
      (Fintype.card K : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun k => E k m = c).card := by
    change ((uniformOfFintype K).bind (PMF.pure ∘ (fun k => E k m))) c = _
    rw [PMF.bind_pure_comp, PMF.map_apply, tsum_fintype]
    simp only [uniformOfFintype_apply, eq_comm (a := c), ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcounts : S.CiphertextIndist ↔ ∀ m m' c,
      (Finset.univ.filter fun k => E k m = c).card =
        (Finset.univ.filter fun k => E k m' = c).card := by
    constructor
    · intro h m m' c
      have hval := DFunLike.congr_fun (h m m') c
      rw [hmass, hmass] at hval
      have hK : (Fintype.card K : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      exact_mod_cast (ENNReal.mul_right_inj (by simp) (by simp [hK])).mp hval
    · intro h m m'
      exact PMF.ext fun c => by rw [hmass, hmass, h m m' c]
  refine ⟨hcounts, ?_, (perfectlySecret_iff_ciphertextIndist S).symm.trans
    (perfectlySecret_iff_indep S), ?_⟩
  · refine ⟨fun h m m' s => congrArg (fun p : PMF C => p.toOuterMeasure s) (h m m'), ?_⟩
    intro h m m'
    exact PMF.toOuterMeasure_injective (MeasureTheory.OuterMeasure.ext (h m m'))
  · intro hMK hKC
    constructor
    · intro h m c
      obtain ⟨k₀⟩ := ‹Nonempty K›
      have hE := ((Fintype.bijective_iff_injective_and_card (E k₀)).mpr
        ⟨(hcorrect k₀).injective, hMK.trans hKC⟩).surjective
      have hsurj : Function.Surjective (fun k => E k m) := by
        intro c'
        obtain ⟨m', hm'⟩ := hE c'
        have hpos : 0 < (Finset.univ.filter fun k => E k m' = c').card :=
          Finset.card_pos.mpr ⟨k₀, by simp [hm']⟩
        rw [← hcounts.mp h m m' c'] at hpos
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
        exact ⟨k, (Finset.mem_filter.mp hk).2⟩
      have hinj := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hKC⟩).injective
      obtain ⟨k, hk⟩ := hsurj c
      exact ⟨k, hk, fun k' hk' => hinj (hk'.trans hk.symm)⟩
    · intro h
      have hcard (m : M) (c : C) : (Finset.univ.filter fun k => E k m = c).card = 1 := by
        obtain ⟨k, hk, hu⟩ := h m c
        rw [Finset.card_eq_one]
        refine ⟨k, Finset.ext fun k' => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨hu k', fun he => he.symm ▸ hk⟩
      exact hcounts.mpr fun m m' c => (hcard m c).trans (hcard m' c).symm

end Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme
