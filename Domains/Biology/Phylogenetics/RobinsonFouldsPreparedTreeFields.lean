/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackPrepareTree
import Mathlib.Tactic.FinCases

/-!
# Read the exact prepared tree fields and their physical bounds

The graph/audit preparer writes only the public output fields and clears
the consumed input fields. A single uniform polynomial bound covers all
these words and the unchanged fields of the original raw input.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords

variable {K : Type} [DecidableEq K]

-- Inspect the original raw and prepared fields at their exact positions.
def preparedTreeDatum (k : Fin 40 ↪ K) (S : Store K) (t : TreeCode) (i : Fin 40) : List Bool :=
  match i.val with
  | 1 | 2 => []
  | 6 => encodeNat t.1.length
  | 7 => List.replicate t.1.length true
  | 8 => bitEncode (t.2.map undirectedEdgeKey)
  | 9 => bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd)
  | 10 => encodeNat (decodeNat (S (k 2)))
  | 11 => S (k 3) ++ List.replicate t.1.length false
  | 12 => S (k 4) ++ List.replicate t.1.length false
  | 13 => (List.replicate t.1.length (List.replicate t.1.length true)).flatten
  | 14 => S (k 5) ++ List.replicate (t.1.length * t.1.length * t.1.length) false
  | _ => S (k i)

/-- **Every observation of the prepared tree store matches its specified field.**

Source: derived here. -/
theorem preparedTreeStore_at (k : Fin 40 ↪ K) (S : Store K) (t : TreeCode) (i : Fin 40) :
    preparedTreeStore k S t (k i) = preparedTreeDatum k S t i := by
  let n := t.1.length
  let T := setTwo S (k 6) (k 7) (encodeNat n) (List.replicate n true)
  let U := update (setTwo T (k 1) (k 9) [] (bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd)))
    (k 8) (bitEncode (t.2.map undirectedEdgeKey))
  have hU (j : Fin 40) (h₁ : j ≠ 1) (h₉ : j ≠ 9) (h₈ : j ≠ 8) : U (k j) = T (k j) := by
    simp only [U, setTwo, update_of_ne (k.injective.ne h₁), update_of_ne (k.injective.ne h₉),
      update_of_ne (k.injective.ne h₈)]
  have hT (j : Fin 40) (h₆ : j ≠ 6) (h₇ : j ≠ 7) : T (k j) = S (k j) := by
    simp only [T, setTwo, update_of_ne (k.injective.ne h₆), update_of_ne (k.injective.ne h₇)]
  have hSame (j : Fin 40) (h : j ≠ 1 ∧ j ≠ 9 ∧ j ≠ 8 ∧ j ≠ 6 ∧ j ≠ 7) : U (k j) = S (k j) :=
    (hU j h.1 h.2.1 h.2.2.1).trans (hT j h.2.2.2.1 h.2.2.2.2)
  have hU7 : U (k 7) = List.replicate n true :=
    (hU 7 (by decide) (by decide) (by decide)).trans (update_self _ _ _)
  change (setTwo (setTwo (setTwo U (k 2) (k 10) [] (encodeNat (decodeNat (U (k 2)))))
    (k 11) (k 12) (U (k 3) ++ List.replicate n false) (U (k 4) ++ List.replicate n false))
    (k 13) (k 14) (List.replicate n (U (k 7))).flatten
    (U (k 5) ++ List.replicate (n * n * n) false)) (k i) = _
  rw [hSame 2 (by decide), hSame 3 (by decide), hSame 4 (by decide), hSame 5 (by decide), hU7]
  fin_cases i <;> simp [preparedTreeDatum, U, T, setTwo, k.injective.eq_iff, n]

/-- **Preparation does not change any stack outside its workspace.**

Source: derived here. -/
theorem preparedTreeStore_preserves (k : Fin 40 ↪ K) (S : Store K) (t : TreeCode)
    (j : K) (hj : ∀ i, j ≠ k i) : preparedTreeStore k S t j = S j := by
  unfold preparedTreeStore preparedAuditStore preparedEdgesStore setTwo
  simp only [Function.Embedding.trans_apply]
  repeat' rw [update_of_ne (hj _)]

/-- **A polynomial bound for every prepared field of one tree.**

Source: derived here. -/
def preparedTreeWordBound (B : ℕ) : ℕ := 10 * B + B * B + B * B * B + 1

/-- **The original raw decoders and valid root give the bound used by the audit machines.**

Source: derived here. -/
theorem preparedTreeStore_length (k : Fin 40 ↪ K) (S : Store K) (t : TreeCode) (B : ℕ)
    (hl : bitDecode (α := List ℕ) (S (k 0)) = some t.1)
    (he : bitDecode (α := List (ℕ × ℕ)) (S (k 1)) = some t.2)
    (hr : decodeNat (S (k 2)) < t.1.length)
    (hB : ∀ i : Fin 40, (S (k i)).length ≤ B) (i : Fin 40) :
    (preparedTreeStore k S t (k i)).length ≤ preparedTreeWordBound B := by
  let n := t.1.length
  have hn : n ≤ B := (decoded_list_length_le hl).trans (hB 0)
  have heLen := preparedEdges_length he
  have hRaw := hB 1
  have hk : (bitEncode (t.2.map undirectedEdgeKey)).length ≤ 8 * B :=
    heLen.2.trans (Nat.mul_le_mul_left 8 hRaw)
  have hend : (bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd)).length ≤ 4 * B :=
    heLen.1.trans (Nat.mul_le_mul_left 4 hRaw)
  have hN : (encodeNat n).length ≤ B := by
    rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
    exact hn.trans_lt (Nat.lt_pow_self (by decide : 1 < 2))
  have hRoot : (encodeNat (decodeNat (S (k 2)))).length ≤ B := by
    rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
    exact (hr.le.trans hn).trans_lt (Nat.lt_pow_self (by decide : 1 < 2))
  have hsq := Nat.mul_le_mul hn hn
  have hcu := Nat.mul_le_mul hsq hn
  have h3 := hB 3
  have h4 := hB 4
  have h5 := hB 5
  dsimp only [n] at hn hN hsq hcu
  simp only [BinaryNatEncoding.length_encodeNat] at hN hRoot
  rw [preparedTreeStore_at]
  fin_cases i <;> dsimp only [preparedTreeDatum] <;>
    simp only [preparedTreeWordBound, List.length_nil, List.length_append, List.length_replicate,
      BinaryNatEncoding.length_encodeNat, length_repeatedWord] <;>
    first | exact (hB _).trans (by omega) | omega

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
