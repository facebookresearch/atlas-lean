/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.CarterWegmanPolynomial

@[expose] public section

/-!
# One revealed polynomial-hash digest predicts another

Over a finite field `F`, on messages of length at most `ℓ`, Boneh and Shoup's polynomial
hash `H_xpoly` is an `(ℓ + 1) / |F|`-DUF, but one revealed digest predicts another
(Exercise 7.29 of *A Graduate Course in Applied Cryptography*, version 0.6): the empty
message hashes to the key itself, and the one-block message `(0)` hashes to its square.
So `H_xpoly` without a pad is not pairwise unpredictable, which is why Carter–Wegman MACs
add the pad of equation (7.33).
-/

namespace Cslib.Crypto.CarterWegman

/-- Boneh and Shoup, Exercise 7.29: an adversary that asks for the hash `t₀ = k` of the empty
message and predicts `t₀ ^ 2` for the message `(0)` wins for every key. -/
theorem pairwisePredictionProbability_xpolyHash_nil {F : Type*} [CommRing F] [Fintype F] {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    pairwisePredictionProbability
      (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => xpolyHash k m.1) ⟨[], by simp⟩
      (fun t => (⟨[0], by simpa using hℓ⟩, t ^ 2)) = 1 := by
  classical
  have hnil : ∀ k : F, xpolyHash k [] = k := fun k => by
    simp [xpolyHash, Cslib.Crypto.PolynomialHashing.polyHash]
  have hpoly : ∀ k : F, Cslib.Crypto.PolynomialHashing.polyHash k [0] = k := by
    intro k
    simp [Cslib.Crypto.PolynomialHashing.polyHash]
  have hsingle : ∀ k : F, xpolyHash k [0] = k ^ 2 := by
    intro k
    simp [xpolyHash, hpoly, pow_two]
  have h01 : ([0] : List F) ≠ [] := by simp
  have hall : ∀ k : F, (⟨[0], by simpa using hℓ⟩ : {m : List F // m.length ≤ ℓ}) ≠
      (⟨[], by simp⟩ : {m : List F // m.length ≤ ℓ}) ∧
      xpolyHash k [0] = (xpolyHash k []) ^ 2 := by
    intro k
    constructor
    · exact fun h => h01 (congrArg Subtype.val h)
    · rw [hsingle, hnil]
  have hmy : ((Finset.univ.filter fun k : F =>
      (⟨[0], by simpa using hℓ⟩ : {m : List F // m.length ≤ ℓ}) ≠
        (⟨[], by simp⟩ : {m : List F // m.length ≤ ℓ}) ∧
        xpolyHash k [0] = (xpolyHash k []) ^ 2).card : ℝ) / Fintype.card F = 1 := by
    have hfilter : (Finset.univ.filter fun k : F =>
        (⟨[0], by simpa using hℓ⟩ : {m : List F // m.length ≤ ℓ}) ≠
          (⟨[], by simp⟩ : {m : List F // m.length ≤ ℓ}) ∧
          xpolyHash k [0] = (xpolyHash k []) ^ 2) = Finset.univ :=
      Finset.filter_true_of_mem (fun k _ => hall k)
    rw [hfilter, Finset.card_univ]
    have hpos : (0 : ℝ) < Fintype.card F :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    rw [div_self (ne_of_gt hpos)]
  unfold pairwisePredictionProbability
  rw [Finset.filter_congr_decidable]
  exact hmy

/-- Hence `H_xpoly` is no `ε`-PUF for `ε < 1` once `ℓ ≥ 1` (Exercise 7.29): the pad of
equation (7.33) is needed. -/
theorem xpolyHash_not_isPairwiseUnpredictable {F : Type*} [CommRing F] [Fintype F] {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : ε < 1) :
    ¬ IsPairwiseUnpredictable
      (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => xpolyHash k m.1) ε := by
  intro h
  obtain ⟨-, -, hpuf⟩ := h
  have hle := hpuf ⟨[], by simp⟩ (fun t => (⟨[0], by simpa using hℓ⟩, t ^ 2))
  have h1 : pairwisePredictionProbability
      (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => xpolyHash k m.1) ⟨[], by simp⟩
      (fun t => (⟨[0], by simpa using hℓ⟩, t ^ 2)) = 1 :=
    pairwisePredictionProbability_xpolyHash_nil hℓ
  rw [h1] at hle
  linarith

end Cslib.Crypto.CarterWegman
