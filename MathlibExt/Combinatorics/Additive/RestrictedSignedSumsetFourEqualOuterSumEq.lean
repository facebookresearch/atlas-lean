/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetFinCoefficients
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-!
# Restricted signed fourfold sumsets with equal first and third gaps

Let five positive integers be in strictly increasing order. Suppose the first and third gaps
are equal, the third and fourth gaps sum to twice the least element, and no single gap equals
twice the least element. Then there are at least 26 distinct restricted signed fourfold sums.
We use two strictly increasing lists of thirteen positive sums, according to whether the second
gap is less or greater than twice the least element, and count their negatives as well.

## References

* Mohan, Raj Kumar Mistri, and Ram Krishna Pandey, *Some Direct and Inverse Problems for the
  Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81,
  pp. 1–36, Lemma 8, pp. 32–34. https://math.colgate.edu/~integers/y81/y81.pdf
-/

namespace MetaMathlibExt

/-- **Restricted signed fourfold sumsets when no gap equals twice the least element, the first and
third gaps agree, and the last two gaps sum to twice the least element.** Let
$a_1 < a_2 < a_3 < a_4 < a_5$ be integers with $a_1 > 0$, let $A = \{a_1, \ldots, a_5\}$ and let
$4^{\wedge}_{\pm} A$ be the restricted signed sumset of $A$. If none of the four gaps
$a_{i+1} - a_i$ ($1 \le i \le 4$) equals $2a_1$, $a_4 - a_3 = a_2 - a_1$ and
$a_5 - a_3 = 2a_1$, then $|4^{\wedge}_{\pm} A| \ge 26$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Lemma 8. -/
public theorem card_restrictedSignedSumset_four_ge_of_equal_outer_gaps_eq
    (a : Fin 5 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hnone : ∀ i : Fin 4, a i.succ - a i.castSucc ≠ 2 * a 0)
    (heq : a 3 - a 2 = a 1 - a 0) (hsum : a 4 - a 2 = 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have ha01 : a 0 < a 1 := ha (by decide)
  have ha12 : a 1 < a 2 := ha (by decide)
  have ha23 : a 2 < a 3 := ha (by decide)
  have ha34 : a 3 < a 4 := ha (by decide)
  have hmiddle : a 2 - a 1 ≠ 2 * a 0 := hnone 1
  -- Each list is ordered by increasing sum; the columns follow the ordering of `a`.
  let rows : List (Fin 5 → ℤ) := if a 2 - a 1 < 2 * a 0 then
    [![1, 1, 0, 1, -1], ![1, 0, 1, 1, -1], ![-1, -1, 1, 1, 0],
      ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1],
      ![1, -1, 0, 1, 1], ![-1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1],
      ![1, 1, 1, 0, 1], ![1, 1, 0, 1, 1], ![1, 0, 1, 1, 1], ![0, 1, 1, 1, 1]]
    else
    [![-1, 0, -1, 1, 1], ![-1, -1, 1, 1, 0], ![-1, -1, 1, 0, 1],
      ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1], ![1, -1, 0, 1, 1],
      ![-1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1], ![1, 1, 1, 0, 1],
      ![1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 0, 1, 1, 1], ![0, 1, 1, 1, 1]]
  have hcoeff : ∀ c ∈ rows, (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ ∑ i, |c i| = 4 := by
    dsimp only [rows]
    split <;> decide +kernel
  let signedRows := (rows.reverse.map fun c i => -c i) ++ rows
  let values := signedRows.map fun c => ∑ i, c i * a i
  have hsize : values.length = 26 := by
    by_cases h : a 2 - a 1 < 2 * a 0 <;> simp [values, signedRows, rows, h]
  -- Reversing the list before negating it gives a single increasing list of all 26 sums.
  have hchain : values.IsChain (· < ·) := by
    dsimp only [values, signedRows, rows]
    split <;>
      simp only [List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.isChain_cons_cons, List.IsChain.singleton, and_true,
        Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        neg_neg, neg_zero, zero_mul, neg_one_mul, one_mul] <;>
      (repeat' constructor <;> omega)
  have hsub : values.toFinset ⊆ restrictedSignedSumset 4 (orderedFinset a) := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hdcoeff, hdcard⟩ := hcoeff d (List.mem_reverse.mp hd)
      apply mem_restrictedSignedSumset_of_fin5_coefficients ha.injective
      · intro i
        rcases hdcoeff i with hi | hi | hi <;> simp [hi]
      · change (∑ i, |-d i|) = (4 : ℤ)
        simpa only [abs_neg] using hdcard
    · obtain ⟨hccoeff, hccard⟩ := hcoeff c hc
      exact mem_restrictedSignedSumset_of_fin5_coefficients ha.injective c hccoeff hccard
  have hnd : values.Nodup := hchain.pairwise.imp fun h => ne_of_lt h
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, hsize] at hcard
  exact_mod_cast hcard

end MetaMathlibExt
