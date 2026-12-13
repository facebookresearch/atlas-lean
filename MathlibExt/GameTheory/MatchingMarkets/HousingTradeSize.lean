/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # The smallest cash-assisted cycle of house trades -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.HousingTradeSize
open Finset

/-- **Gain to an owner in a nontrivial exchange on a ring of houses.** Each owner
starts with its own house. Its cyclic successor is worth $g$ more than its own; every
other foreign house is worth $c$ less. The sequence $a$ lists distinct owners around a
proposed trading cycle and returns to its first owner at the end. Owner $a_i$ receives
the house of $a_{i+1}$. A positive cash transfer to that owner adds to this gain.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.15, p. 192, asks about reallocating
occupied offices. The circular valuations and cash-assisted exchanges are defined here. -/
def gain (n : ℕ) (g c : ℝ) (a : ℕ → ℕ) (i : ℕ) :=
  if a (i + 1)=(a i + 1) % n then g else -c

/-- **A strict trade can need the whole ring without money but many fewer with it.**
For $2≤k≤n$ and $g,c>0$, call a $k$-cycle feasible if all $k$ participants strictly
gain after cash transfers that sum to zero. Such a cycle exists exactly when $k=n$ or
$(k-1)g>c$. Equality does not suffice for a proper cycle. With no transfers a strictly
beneficial cycle exists exactly at $k=n$. Consequently the gap between the minimum
coalition sizes can grow without bound: when $g>c$, two can trade with cash at every
market size, even though all $n$ are needed without cash.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.15, p. 192, concerns improving
reallocations. The minimum-size threshold with and without side payments is proved here. -/
theorem cycles (n k : ℕ) (several : 2 ≤ k) (room : k ≤ n) (g c : ℝ) (good : 0 < g)
    (cost : 0 < c) :
    let valid := fun a : ℕ → ℕ => a k=a 0 ∧ (∀ i<k, a i<n) ∧
      ∀ i<k,∀ j<k, a i=a j → i=j
    let cash := fun a => ∃ t : Fin k → ℝ, (∑ i, t i)=0 ∧ ∀ i : Fin k, 0<gain n g c a i + t i
    ((∃ a, valid a ∧ cash a) ↔ k=n ∨ ((k : ℝ) - 1) * g>c) ∧
      ((∃ a, valid a ∧ ∀ i : Fin k, 0<gain n g c a i) ↔ k=n) := by
  classical
  intro valid cash
  have kn : 0<k := by omega
  have kr : 0<(k : ℝ) := by exact_mod_cast kn
  have all (a : ℕ → ℕ) (ok : valid a) (fwd : ∀ i : Fin k, a (i.val + 1)=(a i + 1) % n) : k=n := by
    have start := ok.2.1 0 kn
    have run (j : ℕ) (le : j≤k) : a j=(a 0 + j) % n := by
      induction j with
      | zero => simp [Nat.mod_eq_of_lt start]
      | succ j ih =>
        have h := fwd ⟨j, by omega⟩; change a (j + 1)=(a j + 1) % n at h
        rw [h, ih (by omega), Nat.mod_add_mod, Nat.add_assoc]
    have e := run k le_rfl; rw [ok.1] at e
    by_contra ne; have sum : a 0 + k < 2 * n := by omega
    by_cases h : a 0 + k<n
    · rw [Nat.mod_eq_of_lt h] at e; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e; omega
  let a := fun i : ℕ => if i=k then 0 else i
  have ok : valid a := by dsimp [valid, a]; grind
  let last : Fin k := ⟨k - 1, by omega⟩
  have canonical (i : Fin k) : gain n g c a i=if k<n ∧ i=last then -c else g := by
    dsimp [gain, a]; have hi := i.isLt
    by_cases e : i.val + 1=k
    · have il : i=last := Fin.ext (by dsimp [last]; omega)
      have hne : i.val≠k := by omega
      simp only [hne, ite_false, e, ite_true]
      rcases lt_or_eq_of_le room with lt|eq
      · simp [Nat.mod_eq_of_lt lt, kn.ne, lt, il]
      · subst n; simp
    · have il : i≠last := by intro eq; subst i; dsimp [last] at e; omega
      simp [e, show i.val≠k by omega, il, Nat.mod_eq_of_lt (show i.val + 1<n by omega)]
  have bal (q : Fin k → ℝ) : (∃ t : Fin k → ℝ, (∑ i, t i)=0 ∧ ∀ i, 0<q i + t i) ↔ 0<∑ i, q i := by
    constructor
    · rintro ⟨t, eq, h⟩; have nonempty : Nonempty (Fin k) := ⟨⟨0, kn⟩⟩
      have z := sum_pos (fun i (_ : i ∈ univ) => h i) univ_nonempty
      rwa [sum_add_distrib, eq, add_zero] at z
    · intro h; let v := (∑ i, q i) / (k : ℝ); refine ⟨fun i => v - q i, ?_, ?_⟩
      · rw [sum_sub_distrib]; simp [v]; field_simp; ring
      · intro i; have pos : 0<v := div_pos h kr; linarith
  have bill (j : Fin k) : (∑ i : Fin k, if i=j then -c else g)=((k : ℝ) - 1) * g - c := by
    calc
      _ = ∑ i : Fin k, (g + (if i=j then -c - g else 0)) := by
        apply sum_congr rfl; intro i _; by_cases e : i=j <;> simp [e]
      _ = _ := by rw [sum_add_distrib]; simp; ring
  have enough (z : k=n ∨ ((k : ℝ) - 1) * g>c) : cash a := by
    apply (bal _).2; simp_rw [canonical]
    rcases lt_or_eq_of_le room with h | h
    · simp only [h, true_and, bill]; rcases z with e|l <;> first | omega | linarith
    · have z : ¬k<n := by omega
      simp only [z, false_and, ite_false, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_pos kr good
  refine ⟨⟨?_, fun h => ⟨a, ok, enough h⟩⟩,⟨?_, ?_⟩⟩
  · rintro ⟨f, v, t⟩; by_cases same : k=n
    · exact Or.inl same
    · right; have imp := mt (all f v) same; push Not at imp; obtain ⟨j, h⟩ := imp
      have bound (i : Fin k) : gain n g c f i ≤ (if i=j then -c else g) := by
        by_cases eq : i=j
        · subst i; simp [gain, h]
        · simp [gain, eq]; split_ifs <;> linarith
      have l := ((bal _).1 t).trans_le (sum_le_sum fun i _ => bound i); rw [bill] at l; linarith
  · rintro ⟨f, v, h⟩; apply all f v; intro i; by_contra ne; have z := h i
    simp [gain, ne] at z; linarith
  · intro eq; exact ⟨a, ok, fun i => by rw [canonical]; simp [eq, good]⟩

end MathlibExt.GameTheory.HousingTradeSize
