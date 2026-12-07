/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetFourUnequalOuterGaps
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetWitnessCount

/-!
# Restricted signed fourfold sumsets with no regular gap

Let five positive integers be in strictly increasing order. Suppose the first and third gaps
are equal, the third and fourth gaps sum to twice the least element, and no single gap equals
twice the least element. Then there are at least 26 distinct restricted signed fourfold sums.
We choose one of two strictly increasing lists of thirteen positive sums, according to whether the
second gap is less or greater than twice the least element, and count their negatives as well.

For five increasing positive integers with no gap equal to twice the least element,
the unequal-first-and-third-gap case follows from Lemma 6. If those gaps agree but the last
two gaps do not sum to twice the minimum, Lemma 7 supplies eleven common witnesses and
two more chosen by collision cases. The exceptional scaled tuples have fixed certificates.

## References

* Mohan, Raj Kumar Mistri, and Ram Krishna Pandey, *Some Direct and Inverse Problems for the
  Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81,
  pp. 1–36, Lemmas 6–9 (Lemma 7, pp. 29–32; Lemma 9, p. 34).
  https://math.colgate.edu/~integers/y81/y81.pdf
* `card_restrictedSignedSumset_four_ge_of_unequal_outer_gaps` in
  `RestrictedSignedSumsetFourUnequalOuterGaps` proves the unequal-gap case.
* The proofs use `mem_restrictedSignedSumset_of_fin_coefficients` and
  `card_restrictedSignedSumset_ge_twice_length` from `RestrictedSignedSumsetWitnessCount`.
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
  let values := rows.map fun c => ∑ i, c i * a i
  have hsize : values.length = 13 := by
    by_cases h : a 2 - a 1 < 2 * a 0 <;> simp [values, rows, h]
  -- Putting zero first proves positivity and strict ordering at once.
  have hchain : (0 :: values).IsChain (· < ·) := by
    dsimp only [values, rows]
    split <;>
      simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.IsChain.singleton,
        and_true, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons, zero_mul, neg_one_mul, one_mul] <;>
      (repeat' constructor <;> omega)
  obtain ⟨hpositive, hordered⟩ := List.pairwise_cons.mp hchain.pairwise
  have hmem : ∀ z ∈ values, z ∈ restrictedSignedSumset 4 (orderedFinset a) := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hccoeff, hccard⟩ := hcoeff c hc
    exact mem_restrictedSignedSumset_of_fin_coefficients (n := 5) ha.injective c hccoeff hccard
  have hcard := card_restrictedSignedSumset_ge_twice_length
    (hordered.imp fun h => ne_of_lt h) hpositive hmem
  rw [hsize] at hcard
  exact_mod_cast hcard

-- The names are the witnesses in Lemma 7; γ₁ vanishes when the two outer gaps agree.
private inductive FourSumWitness
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9
  | beta1 | gamma2 | y4 | y5 | y6 | y7 | z3 | z4 | z5

private def FourSumWitness.coeff : FourSumWitness → Fin 5 → ℤ
  | .x1 => ![-1, 1, -1, 1, 0]
  | .x2 => ![1, 1, -1, 1, 0]
  | .x3 => ![1, -1, 1, 1, 0]
  | .x4 => ![-1, 1, 1, 1, 0]
  | .x5 => ![1, 1, 1, 1, 0]
  | .x6 => ![1, 1, 1, 0, 1]
  | .x7 => ![1, 1, 0, 1, 1]
  | .x8 => ![1, 0, 1, 1, 1]
  | .x9 => ![0, 1, 1, 1, 1]
  | .beta1 => ![-1, -1, 1, 1, 0]
  | .gamma2 => ![1, 1, 1, -1, 0]
  | .y4 => ![-1, -1, 0, 1, 1]
  | .y5 => ![1, -1, 0, 1, 1]
  | .y6 => ![-1, 1, 0, 1, 1]
  | .y7 => ![-1, 0, 1, 1, 1]
  | .z3 => ![1, 1, -1, 0, 1]
  | .z4 => ![1, -1, 1, 0, 1]
  | .z5 => ![-1, 1, 1, 0, 1]

private def fourSum (a c : Fin 5 → ℤ) : ℤ := ∑ i, c i * a i

private def lemmaSevenBase : List FourSumWitness :=
  [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .z5, .y6]

private theorem card_ge_of_four_sum_rows {a : Fin 5 → ℤ} (ha : StrictMono a)
    (rows : List (Fin 5 → ℤ)) (hsize : rows.length = 13)
    (hcoeff : ∀ c ∈ rows, (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ ∑ i, |c i| = 4)
    (hpos : ∀ x ∈ rows.map (fourSum a), 0 < x) (hd : (rows.map (fourSum a)).Nodup) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have h := card_restrictedSignedSumset_ge_twice_length hd hpos (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact mem_restrictedSignedSumset_of_fin_coefficients ha.injective c
      (hcoeff c hc).1 (hcoeff c hc).2)
  rw [List.length_map, hsize] at h
  exact_mod_cast h

private theorem card_ge_of_two_extra_witnesses {a : Fin 5 → ℤ} (ha : StrictMono a)
    (s t : FourSumWitness)
    (hpos : ∀ x ∈ (s :: t :: lemmaSevenBase).map (fourSum a ∘ FourSumWitness.coeff), 0 < x)
    (hd : ((s :: t :: lemmaSevenBase).map (fourSum a ∘ FourSumWitness.coeff)).Nodup) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have hc : ∀ c : FourSumWitness,
      (∀ i, c.coeff i = -1 ∨ c.coeff i = 0 ∨ c.coeff i = 1) ∧ ∑ i, |c.coeff i| = 4 := by
    intro c
    cases c <;> decide
  apply card_ge_of_four_sum_rows ha ((s :: t :: lemmaSevenBase).map FourSumWitness.coeff) rfl
  · intro c hm
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hm
    exact hc r
  · simpa only [List.map_map] using hpos
  · simpa only [List.map_map] using hd

-- A fixed certificate also works when a positive multiple of the input is a positive
-- multiple of the model tuple. This covers the exception stated in terms of `2 * A`.
private theorem card_ge_of_scaled_four_sum_rows {a b : Fin 5 → ℤ} (ha : StrictMono a)
    {d m : ℤ} (hd : 0 < d) (hm : 0 < m) (he : ∀ i, d * a i = m * b i)
    (rows : List (Fin 5 → ℤ)) (hsize : rows.length = 13)
    (hcoeff : ∀ c ∈ rows, (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ ∑ i, |c i| = 4)
    (hpos : ∀ x ∈ rows.map (fourSum b), 0 < x) (hn : (rows.map (fourSum b)).Nodup) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have hscale (c : Fin 5 → ℤ) : d * fourSum a c = m * fourSum b c := by
    simp only [fourSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm d, he, mul_left_comm m]
  apply card_ge_of_four_sum_rows ha rows hsize hcoeff
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have h := Int.mul_pos hm (hpos _ (List.mem_map_of_mem hc))
    rw [← hscale] at h
    rcases Int.mul_pos_iff.mp h with h | h
    · exact h.2
    · omega
  · change List.Pairwise (· ≠ ·) _ at hn ⊢
    rw [List.pairwise_map] at hn ⊢
    refine hn.imp ?_
    intro c e h hce
    have heq : m * fourSum b c = m * fourSum b e := by rw [← hscale, ← hscale, hce]
    exact h (mul_left_cancel₀ hm.ne' heq)

private theorem card_ge_of_one_two_three_four_seven {a : Fin 5 → ℤ} (ha : StrictMono a)
    (hpos : 0 < a 0) (he : ∀ i, a i = a 0 * (![1, 2, 3, 4, 7] : Fin 5 → ℤ) i) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  let rows : List (Fin 5 → ℤ) :=
    [![1, 0, 1, 1, -1], ![1, 1, 1, -1, 0], ![1, -1, -1, 0, 1], ![1, 1, -1, 1, 0],
      ![-1, 1, -1, 0, 1], ![1, 1, 0, -1, 1], ![1, 1, -1, 0, 1], ![0, 1, 1, -1, 1],
      ![1, 0, -1, 1, 1], ![1, 1, 1, 1, 0], ![-1, 1, 1, 0, 1], ![0, -1, 1, 1, 1],
      ![1, 1, 1, 0, 1]]
  refine card_ge_of_scaled_four_sum_rows ha (d := 1) (by decide) hpos
    (fun i => by simpa only [one_mul] using he i) rows rfl ?_ ?_ ?_ <;> decide +kernel

private theorem card_ge_of_one_two_three_four_nine {a : Fin 5 → ℤ} (ha : StrictMono a)
    (hpos : 0 < a 0) (he : ∀ i, a i = a 0 * (![1, 2, 3, 4, 9] : Fin 5 → ℤ) i) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  let rows : List (Fin 5 → ℤ) :=
    [![-1, 0, -1, -1, 1], ![1, 1, 1, -1, 0], ![1, 0, -1, -1, 1], ![1, 1, -1, 1, 0],
      ![1, -1, -1, 0, 1], ![1, -1, 1, 1, 0], ![-1, 1, -1, 0, 1], ![1, 1, 0, -1, 1],
      ![1, 1, -1, 0, 1], ![1, 1, 1, 1, 0], ![1, 0, -1, 1, 1], ![1, -1, 0, 1, 1],
      ![-1, 1, 1, 0, 1]]
  refine card_ge_of_scaled_four_sum_rows ha (d := 1) (by decide) hpos
    (fun i => by simpa only [one_mul] using he i) rows rfl ?_ ?_ ?_ <;> decide +kernel

private theorem card_ge_of_two_three_four_five_seven {a : Fin 5 → ℤ} (ha : StrictMono a)
    (hpos : 0 < a 0) (he : ∀ i, 2 * a i = a 0 * (![2, 3, 4, 5, 7] : Fin 5 → ℤ) i) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  let rows : List (Fin 5 → ℤ) :=
    [![1, -1, 0, -1, 1], ![1, 1, 1, 0, -1], ![1, 1, 0, 1, -1], ![1, 1, 1, -1, 0],
      ![0, 1, 1, 1, -1], ![1, 1, -1, 1, 0], ![1, 1, 0, -1, 1], ![1, 1, -1, 0, 1],
      ![0, 1, 1, -1, 1], ![1, 0, -1, 1, 1], ![1, -1, 0, 1, 1], ![-1, 1, 1, 0, 1],
      ![0, -1, 1, 1, 1]]
  exact card_ge_of_scaled_four_sum_rows ha (by decide) hpos he rows rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Reduce only the finite coefficient table; the resulting inequalities are linear.
local macro "four_sum_arith" : tactic =>
  `(tactic| simp only [fourSum, FourSumWitness.coeff, Fin.sum_univ_five, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, neg_one_mul, one_mul, add_zero, zero_add] at *)

local macro "solve_four_sum_inequalities" : tactic =>
  `(tactic| (
    four_sum_arith
    repeat' apply And.intro
    all_goals first | trivial | omega))

local macro "check_four_sum_extras" : tactic =>
  `(tactic| (
    simp only [lemmaSevenBase, List.map_cons, List.map_nil, Function.comp_apply,
      List.mem_cons, List.not_mem_nil, or_false, not_or, and_true]
    solve_four_sum_inequalities))

set_option maxHeartbeats 600000 in
-- Checking all pairwise collisions in the finite certificates uses a larger local budget.
/-- **Restricted signed fourfold sumsets when no gap equals twice the least element, the first and
third gaps agree, and the last two gaps do not sum to twice the least element.** Let
$a_1 < a_2 < a_3 < a_4 < a_5$ be integers with $a_1 > 0$, let $A = \{a_1, \ldots, a_5\}$ and let
$4^{\wedge}_{\pm} A$ be the restricted signed sumset of $A$. If none of the four gaps
$a_{i+1} - a_i$ ($1 \le i \le 4$) equals $2a_1$, $a_4 - a_3 = a_2 - a_1$ and
$a_5 - a_3 \ne 2a_1$, then $|4^{\wedge}_{\pm} A| \ge 26$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Lemma 7. -/
public theorem card_restrictedSignedSumset_four_ge_of_equal_outer_gaps_ne
    (a : Fin 5 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hnone : ∀ i : Fin 4, a i.succ - a i.castSucc ≠ 2 * a 0)
    (heq : a 3 - a 2 = a 1 - a 0) (hneq : a 4 - a 2 ≠ 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have ha01 : a 0 < a 1 := ha (by decide)
  have ha12 : a 1 < a 2 := ha (by decide)
  have ha23 : a 2 < a 3 := ha (by decide)
  have ha34 : a 3 < a 4 := ha (by decide)
  have hfirst : a 1 - a 0 ≠ 2 * a 0 := hnone 0
  have hsecond : a 2 - a 1 ≠ 2 * a 0 := hnone 1
  have hlast : a 4 - a 3 ≠ 2 * a 0 := hnone 3
  clear hnone
  let v (w : FourSumWitness) := fourSum a w.coeff
  have hbpos : ∀ x ∈ lemmaSevenBase.map v, 0 < x := by
    simp only [lemmaSevenBase, List.map_cons, List.map_nil, List.forall_mem_cons, v]
    solve_four_sum_inequalities
  have hbn : (lemmaSevenBase.map v).Nodup := by
    simp only [lemmaSevenBase, List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
      List.mem_cons, List.not_mem_nil, or_false, not_or, and_true, v]
    solve_four_sum_inequalities
  have use (s t : FourSumWitness) (h : 0 < v s ∧ 0 < v t ∧ v s ≠ v t ∧
      v s ∉ lemmaSevenBase.map v ∧ v t ∉ lemmaSevenBase.map v) :
      ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
    obtain ⟨hs, ht, hst, hsb, htb⟩ := h
    apply card_ge_of_two_extra_witnesses ha s t
    · exact List.forall_mem_cons.mpr ⟨hs, List.forall_mem_cons.mpr ⟨ht, hbpos⟩⟩
    · exact List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim hst hsb,
        List.nodup_cons.mpr ⟨htb, hbn⟩⟩
  by_cases hA : a 3 ≠ a 1 + a 0
  · by_cases hγ : v .gamma2 = v .x1
    · by_cases hβ : v .beta1 = v .x2
      · -- The first three gaps now all equal the minimum.
        by_cases h7 : a 4 = 7 * a 0
        · apply card_ge_of_one_two_three_four_seven ha hpos
          intro i
          fin_cases i <;> dsimp [v] at * <;> four_sum_arith <;> omega
        by_cases h9 : a 4 = 9 * a 0
        · apply card_ge_of_one_two_three_four_nine ha hpos
          intro i
          fin_cases i <;> dsimp [v] at * <;> four_sum_arith <;> omega
        dsimp only [v] at hγ hβ
        exact use .y4 .y5 (by dsimp only [v]; check_four_sum_extras)
      · by_cases hy : v .y5 = v .x5
        · dsimp only [v] at hγ hβ hy
          exact use .beta1 .y7 (by dsimp only [v]; check_four_sum_extras)
        · dsimp only [v] at hγ hβ hy
          exact use .beta1 .y5 (by dsimp only [v]; check_four_sum_extras)
    · by_cases hβ : v .beta1 = v .x2
      · by_cases hy : v .y7 = v .x5
        · dsimp only [v] at hγ hβ hy
          exact use .gamma2 .z3 (by dsimp only [v]; check_four_sum_extras)
        · dsimp only [v] at hγ hβ hy
          exact use .gamma2 .y7 (by dsimp only [v]; check_four_sum_extras)
      · dsimp only [v] at hγ hβ
        exact use .beta1 .gamma2 (by dsimp only [v]; check_four_sum_extras)
  · by_cases hy : v .y7 = v .x5
    · by_cases hz : v .z4 = v .x4
      · apply card_ge_of_two_three_four_five_seven ha hpos
        intro i
        fin_cases i <;> dsimp [v] at * <;> four_sum_arith <;> omega
      · dsimp only [v] at hy hz
        exact use .gamma2 .z4 (by dsimp only [v]; check_four_sum_extras)
    · dsimp only [v] at hy
      exact use .gamma2 .y7 (by dsimp only [v]; check_four_sum_extras)

/-- **Restricted signed 4-fold sumsets when no gap equals twice the minimum.** Let
$a_1 < a_2 < a_3 < a_4 < a_5$ be integers with $a_1 > 0$, let $A = \{a_1, \dots, a_5\}$, and
write $4^{\wedge}_{\pm} A$ for the restricted signed 4-fold sumset of $A$. If
$a_{i+1} - a_i \ne 2a_1$ for every $i \in \{1, 2, 3, 4\}$, then $|4^{\wedge}_{\pm} A| \ge 26$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Lemma 9. -/
public theorem card_restrictedSignedSumset_four_ge_of_no_regular_gap
    (a : Fin 5 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hnone : ∀ i : Fin 4, a i.succ - a i.castSucc ≠ 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  by_cases heq : a 3 - a 2 = a 1 - a 0
  · by_cases hsum : a 4 - a 2 = 2 * a 0
    · exact card_restrictedSignedSumset_four_ge_of_equal_outer_gaps_eq a ha hpos hnone heq hsum
    · exact card_restrictedSignedSumset_four_ge_of_equal_outer_gaps_ne a ha hpos hnone heq hsum
  · exact card_restrictedSignedSumset_four_ge_of_unequal_outer_gaps a ha hpos hnone heq

end MetaMathlibExt
