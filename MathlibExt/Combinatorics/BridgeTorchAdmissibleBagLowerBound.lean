/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BridgeTorchGeneralizationsIsAdmissibleBagForwardCrossingsOfSingleReturns
import MathlibExt.Combinatorics.BridgeTorchWeights
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Lower bound for the weight of an admissible bridge-and-torch bag -/

set_option autoImplicit false

namespace MetaMathlibExt.BridgeTorchGeneralizations

open Finset

private theorem bridgeWeight_nonneg (i : ℕ) : 0 ≤ bridgeWeight i := by
  by_cases hi : 7 ≤ i
  · rw [bridgeWeight_of_seven_le i hi]
    have hi' : (7 : ℚ) ≤ i := by exact_mod_cast hi
    linarith
  · interval_cases i <;> norm_num [bridgeWeight]

private theorem sum_bridgeWeight_Icc (n : ℕ) (hn : 7 ≤ n) :
    (∑ i ∈ Icc 1 n, bridgeWeight i) = 2 / 3 * (n : ℚ) ^ 2 - 2 * n - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h : 7 ≤ n
      · have hinsert : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
          ext i
          simp only [mem_Icc, mem_insert]
          omega
        rw [hinsert, sum_insert (by simp), ih h, bridgeWeight_of_seven_le _ hn]
        push_cast
        ring
      · have he : n = 6 := by omega
        subst n
        rw [show Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) by decide]
        norm_num [Finset.sum_insert, bridgeWeight]

-- Count an index only on its first occurrence; the other contributions are nonnegative.
private theorem sum_bridgeWeight_le_of_covered (F : Multiset (Finset ℕ)) (S : Finset ℕ)
    (hcover : ∀ i ∈ S, ∃ T ∈ F, i ∈ T) :
    (∑ i ∈ S, bridgeWeight i) ≤ (F.map fun T => ∑ i ∈ T, bridgeWeight i).sum := by
  induction F using Multiset.induction_on generalizing S with
  | empty =>
      have hS : S = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
        obtain ⟨T, hT, _⟩ := hcover i hi
        exact Multiset.notMem_zero T hT
      simp [hS]
  | cons T F ih =>
      have htail : ∀ i ∈ S \ T, ∃ U ∈ F, i ∈ U := by
        intro i hi
        obtain ⟨U, hU, hiU⟩ := hcover i (mem_sdiff.mp hi).1
        rcases Multiset.mem_cons.mp hU with rfl | hUF
        · exact ((mem_sdiff.mp hi).2 hiU).elim
        · exact ⟨U, hUF, hiU⟩
      have hjoined : (S \ T) ∪ (S ∩ T) = S := by
        ext i
        simp
      have hdisj : Disjoint (S \ T) (S ∩ T) := by
        refine Finset.disjoint_left.mpr fun i hi ht => ?_
        exact (mem_sdiff.mp hi).2 (mem_inter.mp ht).2
      rw [← hjoined, sum_union hdisj, Multiset.map_cons, Multiset.sum_cons, add_comm]
      exact add_le_add
        (sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ =>
          bridgeWeight_nonneg i)
        (ih _ htail)

private theorem bridgeWeight_sum_local (F : Multiset (Finset ℕ))
    (hF : ∀ T ∈ F, T.Nonempty ∧ 0 ∉ T ∧ T.card ≤ 3) :
    (F.map fun T => ∑ i ∈ T, bridgeWeight i).sum +
        9 / 2 * ((F.map fun T => T.card - 1).sum : ℕ) ≤
      ((F.map fun T => T.sup id + ∑ i ∈ T, i).sum : ℕ) := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons T F ih =>
      obtain ⟨hne, hpos, hcard⟩ := hF T (Multiset.mem_cons_self _ _)
      have hrest := ih fun U hU => hF U (Multiset.mem_cons_of_mem hU)
      have hsup : T.sup id = T.max' hne := by
        refine le_antisymm (Finset.sup_le fun i hi => T.le_max' i hi) ?_
        exact Finset.le_sup (f := id) (T.max'_mem hne)
      have hlocal := bridgeWeight_local_inequality T hne hcard hpos
      rw [← hsup] at hlocal
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr hne)),
        Nat.cast_one, Nat.cast_sum]
      linarith

/-- **Lower bound for the weight of an admissible bag.** For every natural number $n \ge 7$
and every admissible bag $F$ for $n$ people, the weight of $F$ is at least
$\frac{n^2}{6} + 2n - \frac{11}{2}$.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Corollary 18 (`jis-2026-26.5.6-cor-18`). -/
public theorem bagWeight_ge_of_isAdmissibleBag (n : ℕ) (hn : 7 ≤ n)
    (F : Multiset (Finset ℕ)) (hF : IsAdmissibleBag n F) :
    (n : ℝ) ^ 2 / 6 + 2 * n - 11 / 2 ≤ bagWeight n F := by
  obtain ⟨htrips, hcover, hexcess⟩ := hF
  have hlocal := bridgeWeight_sum_local F fun T hT => by
    obtain ⟨hne, hsub, hcard⟩ := htrips T hT
    exact ⟨hne, fun hz => by simpa using (mem_Icc.mp (hsub hz)).1, hcard⟩
  have hcharge := sum_bridgeWeight_le_of_covered F (Icc 1 n) hcover
  rw [sum_bridgeWeight_Icc n hn] at hcharge
  rw [hexcess, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hlocal
  have hrat : (n : ℚ) * n / 6 + 2 * n - 11 / 2 + n * (n + 1) / 2 ≤
      ((F.map fun T => T.sup id + ∑ i ∈ T, i).sum : ℕ) := by
    linarith [sq (n : ℚ)]
  have hreal := (Rat.cast_le (K := ℝ)).mpr hrat
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_natCast, Rat.cast_one] at hreal
  simpa only [bagWeight, pow_two] using le_sub_iff_add_le.mpr hreal

end MetaMathlibExt.BridgeTorchGeneralizations
