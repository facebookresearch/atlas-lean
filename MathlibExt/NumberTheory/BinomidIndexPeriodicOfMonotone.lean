/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BinomidPartialSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Periodic extensions of monotone binomid indices

## References

* Jonathan Caalim and Yu-ichi Tanaka, *Lexicographically Minimal Extension of a Finite
  Binomid Index*, INTEGERS 24 (2024), Article A53, p. 6, Proposition 3. We use the
  partial-sum comparison from its proof and the equality obtained by removing a full period.
-/

namespace MetaMathlibExt

/-- **Monotone finite binomid indices extend periodically.** Let $m \ge 1$ and let
$e_1 \le e_2 \le \cdots \le e_m$ be nonnegative integers. Then the periodic sequence
$(e_1, \dots, e_m, e_1, \dots, e_m, \dots)$ is the lex-minimal extension of $(e_1, \dots, e_m)$.

A non-decreasing finite sequence is automatically a finite binomid index.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Proposition 3
(`integers-2024-A53-prop-3`). -/
public theorem isLexMinimalExtensionOf_periodic_of_monotoneOn {m : ℕ}
    (hm : 0 < m) {e : ℕ → ℕ} (he : MonotoneOn e (Set.Iio m)) :
    IsLexMinimalExtensionOf (fun i => e (i % m)) m := by
  let f (i : ℕ) := e (i % m)
  let s (n : ℕ) := ∑ i ∈ Finset.range n, f i
  have hadd (i j : ℕ) : s (i + j) = s i + ∑ x ∈ Finset.range j, f (i + x) :=
    Finset.sum_range_add f i j
  have hperiod (j : ℕ) : s (m + j) = s m + s j := by
    rw [hadd]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    simp [f]
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j < m) : f i ≤ f j := by
    simpa only [f, Nat.mod_eq_of_lt (hij.trans_lt hj), Nat.mod_eq_of_lt hj] using
      he (show i ∈ Set.Iio m from hij.trans_lt hj) (show j ∈ Set.Iio m from hj) hij
  have hsmall (i j : ℕ) (hi : i < m) (hj : j < m) : s i + s j ≤ s (i + j) := by
    by_cases h : i + j ≤ m
    · rw [hadd]
      apply Nat.add_le_add_left
      exact Finset.sum_le_sum fun x hx =>
        hmono x (i + x) (by omega) ((Nat.add_lt_add_left (Finset.mem_range.mp hx) i).trans_le h)
    · let r := i + j - m
      have hrj : r + (m - i) = j := by dsimp [r]; omega
      have him : i + (m - i) = m := by omega
      have hwrap : m + r = i + j := by dsimp [r]; omega
      have hri : r ≤ i := by dsimp [r]; omega
      have hfirst := hadd r (m - i)
      have hlast := hadd i (m - i)
      have hwhole := hperiod r
      rw [hrj] at hfirst
      rw [him] at hlast
      rw [hwrap] at hwhole
      have hterms : (∑ x ∈ Finset.range (m - i), f (r + x)) ≤
          ∑ x ∈ Finset.range (m - i), f (i + x) := by
        apply Finset.sum_le_sum
        intro x hx
        exact hmono (r + x) (i + x) (by omega)
          ((Nat.add_lt_add_left (Finset.mem_range.mp hx) i).trans_eq him)
      omega
  have hsuper (n : ℕ) : ∀ i j : ℕ, i + j = n → s i + s j ≤ s n := by
    induction n using Nat.strongRecOn
    rename_i n ih
    intro i j hij
    by_cases hi : i < m
    · by_cases hj : j < m
      · simpa only [hij] using hsmall i j hi hj
      · have hrest := ih (i + (j - m)) (by omega) i (j - m) rfl
        have hj' := hperiod (j - m)
        have hn' := hperiod (i + (j - m))
        rw [show m + (j - m) = j by omega] at hj'
        rw [show m + (i + (j - m)) = n by omega] at hn'
        omega
    · have hrest := ih ((i - m) + j) (by omega) (i - m) j rfl
      have hi' := hperiod (i - m)
      have hn' := hperiod ((i - m) + j)
      rw [show m + (i - m) = i by omega] at hi'
      rw [show m + ((i - m) + j) = n by omega] at hn'
      omega
  refine ⟨(isBinomidIndex_iff_partialSum f).1.mpr ?_, ?_⟩
  · intro k n _ hkn
    exact hsuper n (n - k) k (Nat.sub_add_cancel hkn.le)
  · intro γ hγ hagree
    classical
    by_cases h : ∃ i, f i ≠ γ i
    · let j := Nat.find h
      have hne : f j ≠ γ j := Nat.find_spec h
      have hj : m ≤ j := by
        by_contra hlt
        exact hne (hagree j (by omega)).symm
      have heq (i : ℕ) (hi : i < j) : f i = γ i := not_not.mp (Nat.find_min h hi)
      let t (n : ℕ) := ∑ i ∈ Finset.range n, γ i
      have hprefix (n : ℕ) (hn : n ≤ j) : s n = t n :=
        Finset.sum_congr rfl fun i hi => heq i ((Finset.mem_range.mp hi).trans_le hn)
      have hsplit : t (j + 1 - m) + t m ≤ t (j + 1) :=
        (isBinomidIndex_iff_partialSum γ).1.mp hγ m (j + 1) hm (by omega)
      have hf := hperiod (j + 1 - m)
      rw [show m + (j + 1 - m) = j + 1 by omega] at hf
      have hsuc : s (j + 1) = s j + f j := Finset.sum_range_succ ..
      have htsuc : t (j + 1) = t j + γ j := Finset.sum_range_succ ..
      have hbound : s (j + 1) ≤ t (j + 1) := by
        rw [hf, hprefix m hj, hprefix (j + 1 - m) (by omega)]
        simpa only [add_comm (t m)] using hsplit
      rw [hsuc, htsuc, ← hprefix j le_rfl] at hbound
      have hjle : f j ≤ γ j := Nat.le_of_add_le_add_left hbound
      exact Or.inr ⟨j, heq, lt_of_le_of_ne hjle hne⟩
    · left
      funext i
      exact not_not.mp (fun hi => h ⟨i, hi⟩)

end MetaMathlibExt
