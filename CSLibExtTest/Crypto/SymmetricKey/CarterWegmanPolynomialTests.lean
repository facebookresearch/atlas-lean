/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.CarterWegmanPolynomial
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Tests for Carter–Wegman MACs with polynomial hashing

Checks of `xpolyHash` and of Boneh and Shoup's Lemma 7.8:
* the coefficient order of equation (7.23), and the hash of the empty message;
* a difference probability that attains the bound `(ℓ + 1) / p` at `p = 7` and `ℓ = 2`, so the
  bound cannot be lowered there and the universality bound `ℓ / p` fails for `H_xpoly`;
* the edge case `ℓ = 0`, and a composite modulus and unbounded lengths, where the bound fails;
* the case `F = GF(2ⁿ)` of the general theorem, Remark 7.4;
* the attack of Exercise 7.29, which shows that `H_xpoly` without a pad is not a PUF;
* the one-time MAC bound for the padded hash, Theorem 7.12 applied to equation (7.33).
-/

@[expose] public section

namespace Cslib.Crypto.CarterWegman.PolynomialTests

open Cslib.Crypto.Framework Cslib.Crypto.CarterWegman
open Cslib.Crypto.Framework.Migration (prfMac)

/-- Coefficient order of equation (7.23): in `ZMod 7`, `3 ^ 3 + 1 * 3 ^ 2 + 5 * 3 = 51 = 2`. The
reversed message `(5, 1)` would give `5`. -/
theorem xpolyHash_three_one_five : xpolyHash (3 : ZMod 7) [1, 5] = 2 := by
  decide

/-- The empty message hashes to the key. -/
theorem xpolyHash_nil {F : Type*} [CommRing F] (k : F) : xpolyHash k [] = k := by
  simp [xpolyHash, Cslib.Crypto.PolynomialHashing.polyHash]

/-- The power-sum expansion of (7.23) at `[1, 5]` in `ZMod 7` under the key `3`:
`3 ^ 3 + 1 * 3 ^ 2 + 5 * 3 = 51 = 2`, matching `xpolyHash_three_one_five`. -/
theorem xpolyHash_eq_pow_add_sum_three_one_five :
    xpolyHash (3 : ZMod 7) [1, 5] = 3 ^ 3 + 1 * 3 ^ 2 + 5 * 3 := by
  rw [xpolyHash_eq_pow_add_sum]
  decide

/-- A difference probability: in `ZMod 7` the hashes of `(1, 5)` and `()` differ by
`k ^ 3 + k ^ 2 + 4 * k`, which equals `6` exactly for the keys `1`, `2` and `3`. The probability
`3 / 7` is Lemma 7.8's bound `(ℓ + 1) / p` at `ℓ = 2`. -/
theorem differenceProbability_xpolyHash_seven_two :
    differenceProbability
      (fun (k : ZMod 7) (m : {m : List (ZMod 7) // m.length ≤ 2}) => xpolyHash k m.1)
      ⟨[], by decide⟩ ⟨[1, 5], by decide⟩ 6 = 3 / 7 := by
  have hcard0 : (Finset.univ.filter fun k : ZMod 7 =>
      xpolyHash k [1, 5] - xpolyHash k [] = 6).card = 3 := by decide
  have hmy : ((Finset.univ.filter fun k : ZMod 7 =>
      xpolyHash k [1, 5] - xpolyHash k [] = 6).card : ℝ) / Fintype.card (ZMod 7) =
      3 / 7 := by
    rw [hcard0, ZMod.card]
    norm_num
  unfold differenceProbability
  rw [Finset.filter_congr_decidable]
  exact hmy

/-- Lemma 7.8 at `p = 7` and `ℓ = 2`: `H_xpoly` is a `3 / 7`-DUF. -/
theorem xpolyHash_isDifferenceUnpredictable_seven_two :
    IsDifferenceUnpredictable
      (fun (k : ZMod 7) (m : {m : List (ZMod 7) // m.length ≤ 2}) => xpolyHash k m.1)
      (3 / 7) := by
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := @xpolyHash_isDifferenceUnpredictable_zmod 7 2 h7
  norm_num at h
  exact h

/-- The bound of Lemma 7.8 is attained at `p = 7` and `ℓ = 2`: `H_xpoly` is no `ε`-DUF for
`ε < 3 / 7`. In particular the polynomial hash's universality bound `ℓ / p = 2 / 7` fails. -/
theorem xpolyHash_not_isDifferenceUnpredictable_seven_two_of_lt {ε : ℝ} (hε : ε < 3 / 7) :
    ¬ IsDifferenceUnpredictable
      (fun (k : ZMod 7) (m : {m : List (ZMod 7) // m.length ≤ 2}) => xpolyHash k m.1) ε := by
  intro h
  obtain ⟨-, -, hduf⟩ := h
  have hne : (⟨[], by decide⟩ : {m : List (ZMod 7) // m.length ≤ 2}) ≠
      ⟨[1, 5], by decide⟩ := by decide
  have hle := hduf _ _ hne 6
  have h3 : differenceProbability
      (fun (k : ZMod 7) (m : {m : List (ZMod 7) // m.length ≤ 2}) => xpolyHash k m.1)
      ⟨[], by decide⟩ ⟨[1, 5], by decide⟩ 6 = 3 / 7 :=
    differenceProbability_xpolyHash_seven_two
  rw [h3] at hle
  linarith

/-- Edge case `ℓ = 0`: only the empty message has length at most `0`, so `H_xpoly` is a `0`-DUF
there and Lemma 7.8's bound `1 / p` is not attained. -/
theorem xpolyHash_isDifferenceUnpredictable_length_zero {F : Type*} [CommRing F] [Fintype F] :
    IsDifferenceUnpredictable
      (fun (k : F) (m : {m : List F // m.length ≤ 0}) => xpolyHash k m.1) 0 := by
  refine ⟨⟨0⟩, le_refl 0, fun m₀ m₁ hne δ => ?_⟩
  have h0 : m₀.1 = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp m₀.2)
  have h1 : m₁.1 = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp m₁.2)
  have hsame : m₀ = m₁ := Subtype.ext (by rw [h0, h1])
  exact absurd hsame hne

/-- The modulus must be prime: over `ZMod 8` the hashes of `(1)` and `()` differ by `k ^ 2`, which
is `1` for the four odd keys, so the bound `(ℓ + 1) / 8` fails at `ℓ = 1`. -/
theorem not_forall_xpolyHash_isDifferenceUnpredictable_zmod_eight :
    ¬ ∀ ℓ : ℕ, IsDifferenceUnpredictable
      (fun (k : ZMod 8) (m : {m : List (ZMod 8) // m.length ≤ ℓ}) => xpolyHash k m.1)
      (((ℓ : ℝ) + 1) / 8) := by
  intro h
  obtain ⟨-, -, hduf⟩ := h 1
  have hne : (⟨[], by decide⟩ : {m : List (ZMod 8) // m.length ≤ 1}) ≠
      ⟨[1], by decide⟩ := by decide
  have hle := hduf _ _ hne 1
  have hcard0 : (Finset.univ.filter fun k : ZMod 8 =>
      xpolyHash k [1] - xpolyHash k [] = 1).card = 4 := by decide
  have hmy : ((Finset.univ.filter fun k : ZMod 8 =>
      xpolyHash k [1] - xpolyHash k [] = 1).card : ℝ) / Fintype.card (ZMod 8) =
      4 / 8 := by
    rw [hcard0, ZMod.card]
    norm_num
  have hprob : differenceProbability
      (fun (k : ZMod 8) (m : {m : List (ZMod 8) // m.length ≤ 1}) => xpolyHash k m.1)
      ⟨[], by decide⟩ ⟨[1], by decide⟩ 1 = 4 / 8 := by
    unfold differenceProbability
    rw [Finset.filter_congr_decidable]
    exact hmy
  rw [hprob] at hle
  norm_num at hle

/-- The length bound is needed: over `ZMod 3` the messages `(0, 0)` and `()` hash to `k ^ 3` and
`k`, which agree for every key, so on all messages `H_xpoly` is no `ε`-DUF for `ε < 1`. -/
theorem xpolyHash_not_isDifferenceUnpredictable_unbounded {ε : ℝ} (hε : ε < 1) :
    ¬ IsDifferenceUnpredictable (fun (k : ZMod 3) (m : List (ZMod 3)) => xpolyHash k m) ε := by
  intro h
  obtain ⟨-, -, hduf⟩ := h
  have hle := hduf [] [0, 0] (by decide) 0
  have hall : ∀ k : ZMod 3, xpolyHash k [0, 0] - xpolyHash k [] = 0 := by decide
  have hfilter : Finset.univ.filter (fun k : ZMod 3 =>
      xpolyHash k [0, 0] - xpolyHash k [] = 0) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro k _
    exact hall k
  have hmy : ((Finset.univ.filter fun k : ZMod 3 =>
      xpolyHash k [0, 0] - xpolyHash k [] = 0).card : ℝ) / Fintype.card (ZMod 3) = 1 := by
    rw [hfilter, Finset.card_univ, ZMod.card]
    norm_num
  have hprob : differenceProbability (fun (k : ZMod 3) (m : List (ZMod 3)) => xpolyHash k m)
      [] [0, 0] 0 = 1 := by
    unfold differenceProbability
    rw [Finset.filter_congr_decidable]
    exact hmy
  rw [hprob] at hle
  linarith

/-- Remark 7.4: over `GF(2ⁿ)`, whose subtraction is the XOR of coefficient vectors, `H_xpoly` on
messages of length at most `ℓ` is an `(ℓ + 1) / 2 ^ n`-DUF. (For `n = 0` the bound is at
least `1`.) -/
theorem xpolyHash_isDifferenceUnpredictable_galoisField (n ℓ : ℕ) :
    @IsDifferenceUnpredictable (GaloisField 2 n)
      {m : List (GaloisField 2 n) // m.length ≤ ℓ} (GaloisField 2 n)
      (Fintype.ofFinite (GaloisField 2 n)) _
      (fun (k : GaloisField 2 n) (m : {m : List (GaloisField 2 n) // m.length ≤ ℓ}) =>
        xpolyHash k m.1)
      (((ℓ : ℝ) + 1) / 2 ^ n) := by
  have hgen := @xpolyHash_isDifferenceUnpredictable (GaloisField 2 n) _
    (Fintype.ofFinite (GaloisField 2 n)) ℓ
  by_cases hn : n = 0
  · subst hn
    obtain ⟨hne, -, h⟩ := hgen
    refine ⟨hne, by positivity, fun m₀ m₁ hne δ => ?_⟩
    refine le_trans (h m₀ m₁ hne δ) ?_
    have hpos := @Fintype.card_pos (GaloisField 2 0)
      (Fintype.ofFinite (GaloisField 2 0)) ⟨0⟩
    have hcard1 : (1 : ℝ) ≤ (@Fintype.card (GaloisField 2 0)
        (Fintype.ofFinite (GaloisField 2 0)) : ℝ) := by
      exact_mod_cast hpos
    have h2 : ((2 : ℝ) ^ (0 : ℕ)) = 1 := by norm_num
    rw [h2, div_one]
    exact div_le_self (by positivity) hcard1
  · have hcard : @Fintype.card (GaloisField 2 n)
        (Fintype.ofFinite (GaloisField 2 n)) = 2 ^ n := by
      rw [← @Nat.card_eq_fintype_card (GaloisField 2 n)
        (Fintype.ofFinite (GaloisField 2 n))]
      exact GaloisField.card 2 n hn
    rw [hcard] at hgen
    push_cast at hgen
    exact hgen

/-- Boneh and Shoup, Exercise 7.29: an adversary that asks for the hash `t₀ = k` of the empty
message and predicts `t₀ ^ 2` for the message `(0)` wins for every key. -/
theorem pairwisePredictionProbability_xpolyHash_nil {F : Type*} [CommRing F] [Fintype F] {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    pairwisePredictionProbability
      (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => xpolyHash k m.1) ⟨[], by simp⟩
      (fun t => (⟨[0], by simpa using hℓ⟩, t ^ 2)) = 1 := by
  classical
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
    · rw [hsingle, xpolyHash_nil]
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

/-- The Carter–Wegman MAC with `H_xpoly` and a truly random pad is a one-time MAC: Theorem 7.12
applied to equation (7.33). Every forger with at most one tagging query forges with probability at
most `(ℓ + 1) / p`; `1 ≤ ℓ` supplies the two messages that the one-time bound assumes. -/
theorem macAdvantage_prfMac_padHash_xpolyHash_le (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ)
    {R : Type*} (A : MACForger {m : List (ZMod p) // m.length ≤ ℓ} (ZMod p) R)
    (hA : A.QueryBounded 1) :
    macAdvantage
      (prfMac (padHash fun (k : ZMod p) (m : {m : List (ZMod p) // m.length ≤ ℓ}) =>
        xpolyHash k m.1)) A ≤ ((ℓ : ℝ) + 1) / p := by
  have h01 : ([0] : List (ZMod p)) ≠ [] := by simp
  have hnt : Nontrivial {m : List (ZMod p) // m.length ≤ ℓ} :=
    ⟨⟨[0], by simpa using hℓ⟩, ⟨[], by simp⟩, fun h => h01 (congrArg Subtype.val h)⟩
  have hpu := padHash_xpolyHash_isPairwiseUnpredictable_zmod p ℓ
  exact @IsPairwiseUnpredictable.macAdvantage_prfMac_le _ _ _ _ _ _ _ hnt _ _ _ hpu A hA

