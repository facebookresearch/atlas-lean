/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetWitnessCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetAPEquality

/-!
# Restricted signed fourfold sumsets of five positive integers

`scaleFinset` defines dilation and `oddProgression` defines the first odd positive integers.
The fourfold restricted signed sumset of five positive integers has at least 25 elements,
with equality exactly for a dilation of the first five odd positive integers by its minimum.
The proof counts thirteen positive signed sums when a consecutive gap differs from twice
the minimum, and uses the arithmetic-progression equality theorem in the remaining case.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 10.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Dilation of a finite set of integers.** For an integer $d$ and a finite set $B$ of
integers, the dilation $d \cdot B$ is the set $\{db : b \in B\}$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, dilation
notation. -/
public def scaleFinset (d : ℤ) (B : Finset ℤ) : Finset ℤ :=
  B.image (fun b => d * b)

/-- **The first $k$ odd positive integers.** For a natural number $k$, this is the set of integers
$\{1, 3, \dots, 2k - 1\} = \{2i + 1 : 0 \le i < k\}$; it is empty when $k = 0$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, odd-progression
notation. -/
public def oddProgression (k : ℕ) : Finset ℤ :=
  (Finset.range k).image (fun i : ℕ => 2 * (i : ℤ) + 1)

private theorem chain_bound (a : Fin 5 → ℤ) (ha : StrictMono a)
    (rows : List (Fin 5 → ℤ)) (hlen : rows.length = 13)
    (hc : ∀ c ∈ rows, (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ ∑ i, |c i| = 4)
    (hs : (0 :: rows.map (fun c => ∑ i, c i * a i)).IsChain (· < ·)) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  obtain ⟨hp, hd⟩ := List.pairwise_cons.mp hs.pairwise
  have hm : ∀ z ∈ rows.map (fun c => ∑ i, c i * a i),
      z ∈ restrictedSignedSumset 4 (orderedFinset a) := by
    intro z hz
    obtain ⟨c, hcr, rfl⟩ := List.mem_map.mp hz
    exact mem_restrictedSignedSumset_of_fin_coefficients ha.injective c (hc c hcr).1
      (hc c hcr).2
  have hcard := card_restrictedSignedSumset_ge_twice_length
    (hd.imp fun h => ne_of_lt h) hp hm
  simp only [List.length_map, hlen] at hcard
  exact_mod_cast hcard

private theorem certificate_1 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hs0 : 0 < 2 * a 0 + a 1 - a 4)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, 1, -1, 1, 0], ![-1, 1, -1, 0, 1], ![-1, -1, 1, 0, 1],
     ![-1, -1, 0, 1, 1], ![1, -1, 1, 1, 0], ![1, -1, 1, 0, 1],
     ![1, -1, 0, 1, 1], ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1],
     ![1, 1, 1, 1, 0], ![1, 1, 1, 0, 1], ![1, 1, 0, 1, 1],
     ![1, 0, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_2 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0)
    (hs0 : ¬ (0 < 2 * a 0 + a 1 - a 4))
    (hs1 : 0 < -a 1 + 2 * a 2 + a 3 - 2 * a 4)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, 1, -1, 1, 0], ![-1, 1, -1, 0, 1], ![-1, 0, 1, 1, -1],
     ![1, 1, 0, 1, -1], ![1, 1, -1, 1, 0], ![1, 1, -1, 0, 1],
     ![1, 0, 1, 1, -1], ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1],
     ![1, 0, -1, 1, 1], ![0, 1, -1, 1, 1], ![-1, 1, 1, 1, 0],
     ![-1, 1, 1, 0, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_3 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg2 : a 3 - a 2 < 2 * a 0)
    (hs2 : 0 < -2 * a 1 - 2 * a 2 + 2 * a 3)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![1, 1, 1, -1, 0], ![1, -1, -1, 1, 0], ![-1, 1, -1, 1, 0],
     ![-1, 1, -1, 0, 1], ![1, 1, 0, -1, 1], ![1, 0, 1, -1, 1],
     ![0, 1, 1, -1, 1], ![0, -1, -1, 1, 1], ![-1, 0, -1, 1, 1],
     ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1], ![-1, 1, 1, 0, 1],
     ![1, -1, 0, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_4 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg2 : a 3 - a 2 < 2 * a 0)
    (hs0 : ¬ (0 < 2 * a 0 + a 1 - a 4))
    (hs3 : 0 < a 0 - 2 * a 2 + 2 * a 3 - a 4)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![0, -1, 1, -1, 1], ![1, -1, -1, 1, 0], ![1, -1, -1, 0, 1],
     ![-1, 1, -1, 0, 1], ![1, 1, 0, -1, 1], ![1, 0, 1, -1, 1],
     ![0, -1, -1, 1, 1], ![-1, 0, -1, 1, 1], ![-1, -1, 0, 1, 1],
     ![1, -1, 1, 0, 1], ![1, 0, -1, 1, 1], ![1, -1, 0, 1, 1],
     ![0, -1, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_5 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg2 : a 3 - a 2 < 2 * a 0)
    (hs0 : ¬ (0 < 2 * a 0 + a 1 - a 4))
    (hs3 : ¬ (0 < a 0 - 2 * a 2 + 2 * a 3 - a 4))
    (hs4 : 0 < a 1 - 2 * a 2 + 2 * a 3 - a 4)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1], ![-1, 1, -1, 1, 0],
     ![-1, 1, -1, 0, 1], ![1, 1, 0, -1, 1], ![1, 0, 1, -1, 1],
     ![-1, 0, -1, 1, 1], ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1],
     ![1, 0, -1, 1, 1], ![0, 1, -1, 1, 1], ![-1, 1, 0, 1, 1],
     ![-1, 0, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_6 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg2 : a 3 - a 2 < 2 * a 0)
    (hs4 : ¬ (0 < a 1 - 2 * a 2 + 2 * a 3 - a 4))
    (hs5 : 0 < a 0 - 2 * a 2 + a 3)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![1, -1, -1, 1, 0], ![0, -1, 1, -1, 1], ![-1, 0, 1, -1, 1],
     ![-1, 1, -1, 0, 1], ![-1, -1, 1, 0, 1], ![0, -1, -1, 1, 1],
     ![-1, 0, -1, 1, 1], ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1],
     ![-1, 1, 1, 0, 1], ![0, 1, -1, 1, 1], ![-1, 1, 0, 1, 1],
     ![-1, 0, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_7 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg3 : a 4 - a 3 < 2 * a 0)
    (hs5 : ¬ (0 < a 0 - 2 * a 2 + a 3))
    (hs6 : 0 < a 0 - a 1 - 2 * a 2 - 2 * a 3 + 2 * a 4)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![1, 1, 0, 1, -1], ![1, 0, 1, 1, -1], ![0, 1, 1, 1, -1],
     ![1, 0, -1, -1, 1], ![0, 1, -1, -1, 1], ![-1, 1, 0, -1, 1],
     ![-1, 0, 1, -1, 1], ![-1, -1, 1, 0, 1], ![1, -1, 1, 1, 0],
     ![-1, 1, 1, 1, 0], ![1, 0, 1, -1, 1], ![0, 1, 1, -1, 1],
     ![0, 1, -1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_8 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg3 : a 4 - a 3 < 2 * a 0)
    (hs0 : ¬ (0 < 2 * a 0 + a 1 - a 4))
    (hs4 : ¬ (0 < a 1 - 2 * a 2 + 2 * a 3 - a 4))
    (hs6 : ¬ (0 < a 0 - a 1 - 2 * a 2 - 2 * a 3 + 2 * a 4))
    (hs7 : 0 < 2 * a 0 + a 1 - 2 * a 2 - 2 * a 3 + a 4)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![1, 1, 1, 0, -1], ![1, 1, 0, 1, -1], ![-1, -1, 1, 1, 0],
     ![1, 0, -1, -1, 1], ![1, -1, 0, -1, 1], ![0, -1, 1, -1, 1],
     ![-1, 0, 1, -1, 1], ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1],
     ![-1, 1, 1, 1, 0], ![1, 1, 0, -1, 1], ![1, 0, 1, -1, 1],
     ![0, 1, 1, -1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_9 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0)
    (hg2 : a 3 - a 2 < 2 * a 0)
    (hs4 : ¬ (0 < a 1 - 2 * a 2 + 2 * a 3 - a 4))
    (hs5 : ¬ (0 < a 0 - 2 * a 2 + a 3))
    (hs7 : ¬ (0 < 2 * a 0 + a 1 - 2 * a 2 - 2 * a 3 + a 4))
    (hs8 : 0 < -2 * a 0 - 2 * a 2 + 2 * a 3)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![1, 1, 1, -1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, -1, 0, 1],
     ![1, 1, 0, -1, 1], ![1, 0, 1, -1, 1], ![-1, 0, -1, 1, 1],
     ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1], ![1, -1, 0, 1, 1],
     ![0, -1, 1, 1, 1], ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1],
     ![1, 0, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_10 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg2 : a 3 - a 2 < 2 * a 0)
    (hs5 : ¬ (0 < a 0 - 2 * a 2 + a 3))
    (hs8 : ¬ (0 < -2 * a 0 - 2 * a 2 + 2 * a 3))
    (hs9 : 0 < a 1 - 2 * a 2 + a 3)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1], ![-1, 1, -1, 0, 1],
     ![-1, -1, 1, 0, 1], ![-1, 0, -1, 1, 1], ![-1, -1, 0, 1, 1],
     ![1, -1, 1, 0, 1], ![1, 0, -1, 1, 1], ![-1, 1, 1, 0, 1],
     ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 1, 1, 0, 1],
     ![1, 1, 0, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_11 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0)
    (hs9 : ¬ (0 < a 1 - 2 * a 2 + a 3))
    (hs10 : 0 < a 0 - a 2 - a 3 + a 4)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![1, 0, -1, -1, 1], ![1, -1, 0, -1, 1], ![1, -1, -1, 0, 1],
     ![0, -1, 1, -1, 1], ![0, -1, -1, 1, 1], ![-1, -1, 1, 0, 1],
     ![-1, -1, 0, 1, 1], ![1, 0, -1, 1, 1], ![0, 1, -1, 1, 1],
     ![-1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1],
     ![1, 1, 0, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_12 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0)
    (hs9 : ¬ (0 < a 1 - 2 * a 2 + a 3))
    (hs10 : ¬ (0 < a 0 - a 2 - a 3 + a 4))
    (hs11 : 0 < a 0 - a 1 - a 3 + a 4)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![1, -1, 0, -1, 1], ![1, -1, -1, 0, 1], ![0, -1, 1, -1, 1],
     ![-1, -1, 1, 1, 0], ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1],
     ![1, 0, -1, 1, 1], ![0, 1, -1, 1, 1], ![-1, 1, 1, 0, 1],
     ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1],
     ![1, 0, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_13 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0)
    (hg3 : a 4 - a 3 < 2 * a 0)
    (hs0 : ¬ (0 < 2 * a 0 + a 1 - a 4))
    (hs8 : ¬ (0 < -2 * a 0 - 2 * a 2 + 2 * a 3))
    (hs10 : ¬ (0 < a 0 - a 2 - a 3 + a 4))
    (hs11 : ¬ (0 < a 0 - a 1 - a 3 + a 4))
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, 0, 1, 1, -1], ![1, 1, 0, 1, -1], ![-1, -1, 1, 1, 0],
     ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1],
     ![-1, 1, 1, 1, 0], ![-1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1],
     ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1], ![1, 0, 1, 1, 1],
     ![0, 1, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_14 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0)
    (hg2 : a 3 - a 2 < 2 * a 0)
    (he3 : a 4 - a 3 = 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![1, 1, 0, 1, -1], ![-1, 1, -1, 1, 0], ![-1, 1, 0, -1, 1],
     ![-1, 0, 1, -1, 1], ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1],
     ![1, -1, 1, 0, 1], ![-1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1],
     ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1], ![1, 0, 1, 1, 1],
     ![0, 1, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_15 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0)
    (hg2 : a 3 - a 2 < 2 * a 0)
    (hg3 : a 4 - a 3 > 2 * a 0)
    (hs0 : 0 < a 0 - a 1 - a 2 + a 3)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![1, -1, -1, 1, 0], ![-1, -1, -1, 0, 1], ![1, -1, 0, -1, 1],
     ![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1], ![1, 1, 0, -1, 1],
     ![1, 0, 1, -1, 1], ![0, 1, 1, -1, 1], ![1, -1, 1, 0, 1],
     ![-1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1],
     ![1, 1, 0, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_16 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0)
    (hg0 : a 1 - a 0 < 2 * a 0)
    (hg3 : a 4 - a 3 > 2 * a 0)
    (hs0 : ¬ (0 < a 0 - a 1 - a 2 + a 3))
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![1, -1, 0, -1, 1], ![1, -1, -1, 0, 1], ![0, -1, 1, -1, 1],
     ![-1, 0, 1, -1, 1], ![1, 1, 0, -1, 1], ![1, 0, 1, -1, 1],
     ![0, 1, 1, -1, 1], ![0, 1, -1, 1, 1], ![-1, 1, 1, 0, 1],
     ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1],
     ![1, 0, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_17 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0)
    (he2 : a 3 - a 2 = 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![1, 1, 1, -1, 0], ![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1],
     ![-1, 1, -1, 0, 1], ![1, 0, 1, -1, 1], ![-1, -1, 1, 0, 1],
     ![-1, 0, -1, 1, 1], ![-1, -1, 0, 1, 1], ![1, 0, -1, 1, 1],
     ![0, 1, -1, 1, 1], ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1],
     ![1, 1, 0, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_18 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0)
    (hg2 : a 3 - a 2 > 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1], ![1, 1, 0, -1, 1],
     ![-1, 1, -1, 0, 1], ![-1, -1, 1, 0, 1], ![-1, 0, -1, 1, 1],
     ![-1, -1, 0, 1, 1], ![1, 0, -1, 1, 1], ![0, 1, -1, 1, 1],
     ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1],
     ![1, 0, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_19 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0)
    (he0 : a 1 - a 0 = 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![0, -1, 1, -1, 1], ![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1],
     ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1], ![1, 0, -1, 1, 1],
     ![1, -1, 0, 1, 1], ![0, 1, -1, 1, 1], ![0, -1, 1, 1, 1],
     ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1],
     ![1, 0, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_20 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 < 2 * a 0)
    (hg0 : a 1 - a 0 > 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![0, -1, 1, -1, 1], ![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1],
     ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1], ![1, 0, -1, 1, 1],
     ![1, -1, 0, 1, 1], ![0, 1, -1, 1, 1], ![0, -1, 1, 1, 1],
     ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 1, 0, 1, 1],
     ![1, 0, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_21 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (he1 : a 2 - a 1 = 2 * a 0)
    (hg0 : a 1 - a 0 < 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, 1, 0, -1, 1], ![0, -1, 1, -1, 1], ![-1, 0, 1, -1, 1],
     ![1, 0, 1, -1, 1], ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1],
     ![0, 1, -1, 1, 1], ![1, -1, 0, 1, 1], ![-1, 1, 0, 1, 1],
     ![0, -1, 1, 1, 1], ![-1, 0, 1, 1, 1], ![1, 0, 1, 1, 1],
     ![0, 1, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_22 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (he1 : a 2 - a 1 = 2 * a 0)
    (he0 : a 1 - a 0 = 2 * a 0)
    (hg2 : a 3 - a 2 < 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, 1, 1, -1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, -1, 0, 1],
     ![-1, 0, 1, -1, 1], ![1, 1, -1, 0, 1], ![-1, 0, -1, 1, 1],
     ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1],
     ![0, 1, -1, 1, 1], ![-1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1],
     ![1, 1, 1, 0, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_23 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (he1 : a 2 - a 1 = 2 * a 0)
    (he0 : a 1 - a 0 = 2 * a 0)
    (he2 : a 3 - a 2 = 2 * a 0)
    (hg3 : a 4 - a 3 < 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, 1, 0, 1, -1], ![1, 1, 1, -1, 0], ![-1, 0, 1, 1, -1],
     ![-1, 1, -1, 1, 0], ![-1, 0, 1, -1, 1], ![1, 1, -1, 1, 0],
     ![0, -1, -1, 1, 1], ![-1, -1, 1, 1, 0], ![-1, -1, 1, 0, 1],
     ![1, -1, 1, 1, 0], ![-1, -1, 0, 1, 1], ![0, 1, -1, 1, 1],
     ![-1, 1, 1, 1, 0]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_24 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (he1 : a 2 - a 1 = 2 * a 0)
    (he0 : a 1 - a 0 = 2 * a 0)
    (he2 : a 3 - a 2 = 2 * a 0)
    (hg3 : a 4 - a 3 > 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, -1, -1, 0, 1], ![1, -1, -1, 0, 1], ![-1, 1, 0, -1, 1],
     ![-1, 0, 1, -1, 1], ![0, -1, -1, 1, 1], ![-1, -1, 1, 0, 1],
     ![-1, -1, 0, 1, 1], ![0, 1, -1, 1, 1], ![-1, 1, 1, 0, 1],
     ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 0, 1, 1, 1],
     ![0, 1, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_25 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (he1 : a 2 - a 1 = 2 * a 0)
    (he0 : a 1 - a 0 = 2 * a 0)
    (hg2 : a 3 - a 2 > 2 * a 0)
    (hg3 : a 4 - a 3 < 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, 1, 0, 1, -1], ![-1, 0, 1, 1, -1], ![-1, 0, 1, -1, 1],
     ![-1, 1, -1, 0, 1], ![1, 1, -1, 1, 0], ![1, 1, -1, 0, 1],
     ![-1, -1, 1, 1, 0], ![-1, -1, 1, 0, 1], ![1, -1, 1, 1, 0],
     ![1, -1, 1, 0, 1], ![-1, 1, 1, 1, 0], ![-1, 1, 1, 0, 1],
     ![1, 1, 1, 1, 0]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_26 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (he1 : a 2 - a 1 = 2 * a 0)
    (he0 : a 1 - a 0 = 2 * a 0)
    (hg2 : a 3 - a 2 > 2 * a 0)
    (he3 : a 4 - a 3 = 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, -1, -1, 0, 1], ![1, -1, -1, 0, 1], ![-1, 1, -1, 1, 0],
     ![-1, 1, -1, 0, 1], ![-1, -1, 1, 1, 0], ![-1, -1, 1, 0, 1],
     ![1, -1, 1, 0, 1], ![-1, 1, 1, 1, 0], ![-1, 1, 1, 0, 1],
     ![1, 1, 1, 0, 1], ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1],
     ![1, 0, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_27 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (he1 : a 2 - a 1 = 2 * a 0)
    (he0 : a 1 - a 0 = 2 * a 0)
    (hg2 : a 3 - a 2 > 2 * a 0)
    (hg3 : a 4 - a 3 > 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![0, 1, -1, -1, 1], ![-1, -1, -1, 0, 1], ![1, -1, -1, 0, 1],
     ![-1, 1, -1, 0, 1], ![1, 1, -1, 0, 1], ![-1, -1, 1, 0, 1],
     ![-1, 0, -1, 1, 1], ![-1, -1, 0, 1, 1], ![0, 1, -1, 1, 1],
     ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 0, 1, 1, 1],
     ![0, 1, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_28 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (he1 : a 2 - a 1 = 2 * a 0)
    (hg0 : a 1 - a 0 > 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![0, -1, 1, -1, 1], ![-1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1],
     ![1, 0, 1, -1, 1], ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1],
     ![1, -1, 0, 1, 1], ![0, 1, -1, 1, 1], ![0, -1, 1, 1, 1],
     ![-1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 0, 1, 1, 1],
     ![0, 1, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_29 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hg1 : a 2 - a 1 > 2 * a 0)
    (hg2 : a 3 - a 2 < 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, 1, -1, 1, 0], ![-1, 1, -1, 0, 1], ![1, 1, 0, -1, 1],
     ![-1, 0, 1, -1, 1], ![-1, 0, -1, 1, 1], ![-1, -1, 1, 0, 1],
     ![-1, -1, 0, 1, 1], ![1, -1, 1, 0, 1], ![-1, 1, 1, 0, 1],
     ![-1, 1, 0, 1, 1], ![1, 1, 1, 0, 1], ![1, 1, 0, 1, 1],
     ![-1, 0, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_30 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hpos : 0 < a 0)
    (hg1 : a 2 - a 1 > 2 * a 0)
    (he2 : a 3 - a 2 = 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![1, 1, 1, -1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, -1, 0, 1],
     ![-1, 0, 1, -1, 1], ![1, 0, 1, -1, 1], ![-1, 0, -1, 1, 1],
     ![-1, -1, 1, 0, 1], ![-1, -1, 0, 1, 1], ![-1, 1, 1, 0, 1],
     ![-1, 1, 0, 1, 1], ![1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1],
     ![1, 0, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem certificate_31 (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hpos : 0 < a 0)
    (hg1 : a 2 - a 1 > 2 * a 0)
    (hg2 : a 3 - a 2 > 2 * a 0)
    : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  apply chain_bound a ha
    [![-1, 1, 0, -1, 1], ![1, 1, 0, -1, 1], ![-1, 0, 1, -1, 1],
     ![1, 0, 1, -1, 1], ![-1, -1, 1, 0, 1], ![1, -1, 1, 0, 1],
     ![-1, -1, 0, 1, 1], ![1, -1, 0, 1, 1], ![-1, 1, 0, 1, 1],
     ![1, 1, 0, 1, 1], ![-1, 0, 1, 1, 1], ![1, 0, 1, 1, 1],
     ![0, 1, 1, 1, 1]] rfl
  · decide +kernel
  · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.IsChain.singleton, and_true, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      neg_one_mul, one_mul]
    repeat' constructor <;> omega

private theorem nonextremal_bound (a : Fin 5 → ℤ) (ha : StrictMono a)
    (hpos : 0 < a 0) (hn : ¬ ∀ i : Fin 4, a i.succ - a i.castSucc = 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  by_cases hg1 : a 2 - a 1 < 2 * a 0
  · by_cases hg0 : a 1 - a 0 < 2 * a 0
    · by_cases hg2 : a 3 - a 2 < 2 * a 0
      · by_cases hg3 : a 4 - a 3 < 2 * a 0
        · by_cases hs0 : 0 < 2 * a 0 + a 1 - a 4
          · exact certificate_1 a ha hs0
          · by_cases hs1 : 0 < -a 1 + 2 * a 2 + a 3 - 2 * a 4
            · exact certificate_2 a ha hg1 hs0 hs1
            · by_cases hs2 : 0 < -2 * a 1 - 2 * a 2 + 2 * a 3
              · exact certificate_3 a ha hg2 hs2
              · by_cases hs3 : 0 < a 0 - 2 * a 2 + 2 * a 3 - a 4
                · exact certificate_4 a ha hg2 hs0 hs3
                · by_cases hs4 : 0 < a 1 - 2 * a 2 + 2 * a 3 - a 4
                  · exact certificate_5 a ha hg2 hs0 hs3 hs4
                  · by_cases hs5 : 0 < a 0 - 2 * a 2 + a 3
                    · exact certificate_6 a ha hg2 hs4 hs5
                    · by_cases hs6 : 0 < a 0 - a 1 - 2 * a 2 - 2 * a 3 + 2 * a 4
                      · exact certificate_7 a ha hg3 hs5 hs6
                      · by_cases hs7 : 0 < 2 * a 0 + a 1 - 2 * a 2 - 2 * a 3 + a 4
                        · exact certificate_8 a ha hg3 hs0 hs4 hs6 hs7
                        · by_cases hs8 : 0 < -2 * a 0 - 2 * a 2 + 2 * a 3
                          · exact certificate_9 a ha hg1 hg2 hs4 hs5 hs7 hs8
                          · by_cases hs9 : 0 < a 1 - 2 * a 2 + a 3
                            · exact certificate_10 a ha hg2 hs5 hs8 hs9
                            · by_cases hs10 : 0 < a 0 - a 2 - a 3 + a 4
                              · exact certificate_11 a ha hg1 hs9 hs10
                              · by_cases hs11 : 0 < a 0 - a 1 - a 3 + a 4
                                · exact certificate_12 a ha hg1 hs9 hs10 hs11
                                · exact certificate_13 a ha hg1 hg3 hs0 hs8 hs10 hs11
        · by_cases he3 : a 4 - a 3 = 2 * a 0
          · exact certificate_14 a ha hg1 hg2 he3
          · have hg3 : a 4 - a 3 > 2 * a 0 := by omega
            by_cases hs0 : 0 < a 0 - a 1 - a 2 + a 3
            · exact certificate_15 a ha hg1 hg2 hg3 hs0
            · exact certificate_16 a ha hg1 hg0 hg3 hs0
      · by_cases he2 : a 3 - a 2 = 2 * a 0
        · exact certificate_17 a ha hg1 he2
        · have hg2 : a 3 - a 2 > 2 * a 0 := by omega
          exact certificate_18 a ha hg1 hg2
    · by_cases he0 : a 1 - a 0 = 2 * a 0
      · exact certificate_19 a ha hg1 he0
      · have hg0 : a 1 - a 0 > 2 * a 0 := by omega
        exact certificate_20 a ha hg1 hg0
  · by_cases he1 : a 2 - a 1 = 2 * a 0
    · by_cases hg0 : a 1 - a 0 < 2 * a 0
      · exact certificate_21 a ha he1 hg0
      · by_cases he0 : a 1 - a 0 = 2 * a 0
        · by_cases hg2 : a 3 - a 2 < 2 * a 0
          · exact certificate_22 a ha he1 he0 hg2
          · by_cases he2 : a 3 - a 2 = 2 * a 0
            · by_cases hg3 : a 4 - a 3 < 2 * a 0
              · exact certificate_23 a ha he1 he0 he2 hg3
              · by_cases he3 : a 4 - a 3 = 2 * a 0
                · exact (hn (by intro i; fin_cases i <;> assumption)).elim
                · have hg3 : a 4 - a 3 > 2 * a 0 := by omega
                  exact certificate_24 a ha he1 he0 he2 hg3
            · have hg2 : a 3 - a 2 > 2 * a 0 := by omega
              by_cases hg3 : a 4 - a 3 < 2 * a 0
              · exact certificate_25 a ha he1 he0 hg2 hg3
              · by_cases he3 : a 4 - a 3 = 2 * a 0
                · exact certificate_26 a ha he1 he0 hg2 he3
                · have hg3 : a 4 - a 3 > 2 * a 0 := by omega
                  exact certificate_27 a ha he1 he0 hg2 hg3
        · have hg0 : a 1 - a 0 > 2 * a 0 := by omega
          exact certificate_28 a ha he1 hg0
    · have hg1 : a 2 - a 1 > 2 * a 0 := by omega
      by_cases hg2 : a 3 - a 2 < 2 * a 0
      · exact certificate_29 a ha hg1 hg2
      · by_cases he2 : a 3 - a 2 = 2 * a 0
        · exact certificate_30 a ha hpos hg1 he2
        · have hg2 : a 3 - a 2 > 2 * a 0 := by omega
          exact certificate_31 a ha hpos hg1 hg2

private theorem odd_image (m : ℤ) :
    orderedFinset (fun i : Fin 5 => m * (2 * (i : ℤ) + 1)) =
      scaleFinset m (oddProgression 5) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨2 * (i : ℤ) + 1,
      Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩, hi⟩
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, hxy⟩

private theorem odd_card (m : ℤ) (hm : 0 < m) :
    ((restrictedSignedSumset 4 (scaleFinset m (oddProgression 5))).card : ℤ) = 25 := by
  let a : Fin 5 → ℤ := fun i => m * (2 * (i : ℤ) + 1)
  have ha : StrictMono a := by
    intro i j hij
    have h : (i : ℤ) < (j : ℤ) := by exact_mod_cast hij
    exact mul_lt_mul_of_pos_left (by omega : 2 * (i : ℤ) + 1 < 2 * (j : ℤ) + 1) hm
  have hp : 0 < a 0 := by simpa [a] using hm
  have hap : IsIndexedAP a (2 * m) := by
    refine ⟨by omega, fun i j hij => ?_⟩
    have h : (j : ℤ) = (i : ℤ) + 1 := by exact_mod_cast hij.symm
    dsimp only [a]
    rw [h]
    ring
  have hc := (card_restrictedSignedSumset_ap_ge 4 5 (by decide) (by decide) a (2 * m)
    ha hp hap).2.mpr (by simp [a])
  convert hc using 1 <;> norm_num [a, odd_image]

private theorem regular_form (a : Fin 5 → ℤ)
    (hg : ∀ i : Fin 4, a i.succ - a i.castSucc = 2 * a 0) :
    orderedFinset a = scaleFinset (a 0) (oddProgression 5) := by
  have h0 : a 1 - a 0 = 2 * a 0 := hg 0
  have h1 : a 2 - a 1 = 2 * a 0 := hg 1
  have h2 : a 3 - a 2 = 2 * a 0 := hg 2
  have h3 : a 4 - a 3 = 2 * a 0 := hg 3
  have ht : a = fun i : Fin 5 => a 0 * (2 * (i : ℤ) + 1) := by
    funext i
    fin_cases i <;> norm_num <;> omega
  calc
    orderedFinset a = orderedFinset (fun i : Fin 5 => a 0 * (2 * (i : ℤ) + 1)) :=
      congrArg orderedFinset ht
    _ = _ := odd_image _

/-- **Restricted signed fourfold sumsets of five positive integers.** Let $A$ be a set of five
positive integers and let $4^{\wedge}_{\pm} A$ be the restricted signed sumset of $A$. For an
integer $m$ and a set $B$ of integers write $m \cdot B = \{mb : b \in B\}$. Then
$|4^{\wedge}_{\pm} A| \ge 25$, and $|4^{\wedge}_{\pm} A| = 25$ if and only if
$A = m \cdot \{1, 3, 5, 7, 9\}$ for $m = \min A$.

The source states the equality case only in the direction that equality forces this form; the
converse is included here.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 10. -/
public theorem card_restrictedSignedSumset_four_five_ge
    (A : Finset ℤ) (hcard : A.card = 5) (hpos : ∀ a ∈ A, 0 < a) :
    ((restrictedSignedSumset 4 A).card : ℤ) ≥ 25 ∧
    (((restrictedSignedSumset 4 A).card : ℤ) = 25 ↔
      ∃ m ∈ A, (∀ a ∈ A, m ≤ a) ∧ A = scaleFinset m (oddProgression 5))
    := by
  let a : Fin 5 → ℤ := A.orderEmbOfFin hcard
  have ha : StrictMono a := (A.orderEmbOfFin hcard).strictMono
  have hA : orderedFinset a = A := A.image_orderEmbOfFin_univ hcard
  have hp : 0 < a 0 := hpos _ (A.orderEmbOfFin_mem hcard 0)
  have heq : ((restrictedSignedSumset 4 A).card : ℤ) = 25 ↔
      ∃ m ∈ A, (∀ x ∈ A, m ≤ x) ∧ A = scaleFinset m (oddProgression 5) := by
    constructor
    · intro hc
      have hg : ∀ i : Fin 4, a i.succ - a i.castSucc = 2 * a 0 := by
        by_contra hn
        have hb := nonextremal_bound a ha hp hn
        rw [hA] at hb
        omega
      refine ⟨a 0, A.orderEmbOfFin_mem hcard 0, ?_, hA.symm.trans (regular_form a hg)⟩
      intro x hx
      rw [← hA] at hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ha.monotone (Fin.zero_le i)
    · rintro ⟨m, hm, _, rfl⟩
      exact odd_card m (hpos m hm)
  refine ⟨?_, heq⟩
  by_cases hg : ∀ i : Fin 4, a i.succ - a i.castSucc = 2 * a 0
  · have hform := hA.symm.trans (regular_form a hg)
    have hc := odd_card (a 0) hp
    rw [← hform] at hc
    omega
  · have hb := nonextremal_bound a ha hp hg
    rw [hA] at hb
    omega

end

end MetaMathlibExt
