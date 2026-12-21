/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! # Heavy transversals in fractional assignments -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.HeavyTransversal

open Finset

/-- **A heavy perfect matching.** In an $N$ by $N$ fractional assignment with nonnegative
real entries and every row and column summing to one, there is a bijection matching each
row to a column with entry at least $4/(N+1)^2$. Ties at the threshold are included.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 3.4, p. 71, asks for a permutation
decomposition. The quantitative threshold is proved here. -/
theorem matching {I J : Type*} [Fintype I] [Fintype J] (card : Fintype.card I = Fintype.card J)
    (A : I → J → ℝ) (nn : ∀ i j, 0 ≤ A i j) (row : ∀ i, (∑ j, A i j) = 1)
    (col : ∀ j, (∑ i, A i j) = 1) :
    ∃ f : I ≃ J, ∀ i, 4 / ((Fintype.card I : ℝ) + 1) ^ 2 ≤ A i (f i) := by
  classical
  let N := Fintype.card I; let d := 4 / ((N : ℝ) + 1) ^ 2
  let adj := fun i => univ.filter (fun j => d ≤ A i j)
  have hall (S : Finset I) : S.card ≤ (S.biUnion adj).card := by
    by_contra! fail
    have size := card_le_univ S
    obtain ⟨T, inc, nt⟩ := exists_superset_card_eq (s := S.biUnion adj)
      (show (S.biUnion adj).card ≤ S.card - 1 by omega) (show S.card - 1 ≤ Fintype.card J by omega)
    have npos : 0 < S.card := by omega
    have ncomp : Tᶜ.card = N + 1 - S.card := by rw [card_compl, nt,← card]; dsimp [N]; omega
    have cp : Tᶜ.Nonempty := card_pos.mp (by rw [ncomp]; dsimp [N]; omega)
    have small (i) (hi : i ∈ S) (j) (hj : j ∈ Tᶜ) : A i j < d := by
      by_contra! large
      exact (mem_compl.mp hj) (inc (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, large⟩⟩))
    have out := sum_lt_sum_of_nonempty (card_pos.mp npos) (fun i hi =>
      sum_lt_sum_of_nonempty cp (fun j hj => small i hi j hj))
    have inside : (∑ i ∈ S,∑ j ∈ T, A i j) ≤ (T.card : ℝ) := by
      rw [sum_comm]; have bound (j : J) : (∑ i ∈ S, A i j) ≤ 1 := by
        rw [← col j]; exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => nn i j)
      simpa using sum_le_sum (s := T) (fun j _ => bound j)
    have both : (∑ i ∈ S,∑ j ∈ T, A i j) + (∑ i ∈ S,∑ j ∈ Tᶜ, A i j) = S.card := by
      rw [← sum_add_distrib]; simp_rw [sum_add_sum_compl, row]; simp
    have tcast : (T.card : ℝ) + 1 = S.card := by exact_mod_cast (show T.card + 1=S.card by omega)
    have ccast : (Tᶜ.card : ℝ) + (S.card : ℝ) = (N : ℝ) + 1 := by
      exact_mod_cast (show Tᶜ.card + S.card=N + 1 by rw [ncomp]; dsimp [N]; omega)
    simp only [sum_const, nsmul_eq_mul] at out
    have gt : 1 < S.card * (Tᶜ.card * d) := by linarith
    have pos : 0 < ((N : ℝ) + 1) ^ 2 := by positivity
    dsimp [d] at gt; field_simp [pos.ne'] at gt
    nlinarith [sq_nonneg ((S.card : ℝ) - Tᶜ.card), congrArg (fun t : ℝ => t ^ 2) ccast]
  obtain ⟨f, inj, ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' adj).1 hall
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, card⟩), ?_⟩
  intro i; exact (mem_filter.mp (ok i)).2

/-- **An odd-dimensional doubly stochastic matrix with a small entry on every matching.**
Split $2k+1$ rows into groups of $k+1$ and $k$, and the columns into groups of $k$ and $k+1$.
In the first $k+1$ rows put $1/(k+1)$ in the first $k$ columns and $1/(k+1)^2$ in the last
$k+1$; in the last $k$ rows put $0$ and $1/(k+1)$. The entries are nonnegative, every row and
column sums to one, and every bijection from rows to columns uses an entry equal to
$1/(k+1)^2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 3.4, p. 71, concerns doubly stochastic
assignments. This matrix is constructed here. -/
theorem odd_block_example (k : ℕ) : let m := (k : ℝ) + 1
    let A : Fin (k + 1) ⊕ Fin k → Fin k ⊕ Fin (k + 1) → ℝ := fun i j =>
      Sum.elim (fun _ => Sum.elim (fun _ => 1 / m) (fun _ => 1 / m ^ 2) j)
        (fun _ => Sum.elim (fun _ => 0) (fun _ => 1 / m) j) i
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, (∑ j, A i j) = 1) ∧ (∀ j, (∑ i, A i j) = 1) ∧
      ∀ f : (Fin (k + 1) ⊕ Fin k) ≃ (Fin k ⊕ Fin (k + 1)), ∃ i, A i (f i)=1 / m ^ 2 := by
  intro m A; have pm : 0 < m := by dsimp [m]; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; cases i <;> cases j <;> dsimp [A] <;> positivity
  · intro i; cases i <;> rw [Fintype.sum_sum_type] <;> simp [A, m] <;> field_simp
  · intro j; cases j <;> rw [Fintype.sum_sum_type] <;> simp [A, m] <;> field_simp; ring
  · intro f; by_contra! no
    have left (i : Fin (k + 1)) : ∃ j : Fin k, f (.inl i) = .inl j := by
      cases e : f (.inl i) with
      | inl j => exact ⟨j, rfl⟩
      | inr j => exact (no (.inl i) (by rw [e]; rfl)).elim
    choose g map using left
    have inj : Function.Injective g := by
      intro i j eq; have e : f (.inl i) = f (.inl j) := by rw [map, map, eq]
      exact Sum.inl.inj (f.injective e)
    have := Fintype.card_le_of_injective g inj; simp at this

end MathlibExt.GameTheory.HeavyTransversal
