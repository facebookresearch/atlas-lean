/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SlowANim
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Slow {1, 2}-Nim on four stacks

For a position on four stacks in nondecreasing order, the losing positions are exactly those
with all heights even or with the first height even and the remaining three odd. For labelled
stacks, the latter case means that the unique even stack is strictly shortest.

## References

* Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
  Slow$A$-Nim*, INTEGERS 26 (2026), Article G3, pp. 1–25, Theorem 3(2) (p. 6).
* The use of `IsPPositionSet.eq` follows `slowANim_one_two_three_isP_iff` in
  `MathlibExt.GameTheory.SlowANimThreeStacks`.
-/

namespace MetaMathlibExt

private def fourStackKernel (p : Fin 4 → ℕ) : Prop :=
  (∀ i, p i % 2 = 0) ∨ ∃ e, p e % 2 = 0 ∧ ∀ i ≠ e, p i % 2 = 1 ∧ p e < p i

private theorem fourStackKernel_no_move {p q : Fin 4 → ℕ}
    (hp : fourStackKernel p) (hm : q ∈ (slowANimGame 4 {1, 2}).moves p) :
    ¬ fourStackKernel q := by
  intro hq
  obtain ⟨hstep, hlo, hhi⟩ := mem_slowANimGame_moves_one_two_iff.mp hm
  simp only [Fin.sum_univ_four] at hlo hhi
  have allFour (P : Fin 4 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    rfl
  have indices (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    fin_cases i <;> decide
  rw [allFour] at hstep
  rcases hp with hp | ⟨i, hi, hpi⟩ <;> rcases hq with hq | ⟨j, hj, hqj⟩
  · rw [allFour] at hp hq
    omega
  · rcases indices j with rfl | rfl | rfl | rfl <;> simp [allFour] at hp hqj <;> omega
  · rcases indices i with rfl | rfl | rfl | rfl <;> simp [allFour] at hq hpi <;> omega
  · rcases indices i with rfl | rfl | rfl | rfl <;>
      rcases indices j with rfl | rfl | rfl | rfl <;> simp [allFour] at hpi hqj <;> omega

private theorem fourStackAfter_is_move (p : Fin 4 → ℕ) (S : Finset (Fin 4))
    (hne : S.Nonempty) (hcard : S.card ≤ 2) (hpos : ∀ i ∈ S, 0 < p i) :
    slowANimAfter p S ∈ (slowANimGame 4 {1, 2}).moves p := by
  apply mem_slowANimGame_moves_one_two_iff.mpr
  have hsum := sum_slowANimAfter_add_card p S hpos
  have hc := hne.card_pos
  refine ⟨fun i => ?_, by omega, by omega⟩
  by_cases h : i ∈ S <;> simp only [slowANimAfter, h, ite_true, ite_false] <;> omega

private theorem fourStackKernel_has_move (p : Fin 4 → ℕ) (hp : ¬ fourStackKernel p) :
    ∃ q ∈ (slowANimGame 4 {1, 2}).moves p, fourStackKernel q := by
  let S := Finset.univ.filter fun i => p i % 2 = 1
  have hS (i : Fin 4) : i ∈ S ↔ p i % 2 = 1 := by simp [S]
  have hpos : ∀ i ∈ S, 0 < p i := fun i hi => by have := (hS i).mp hi; omega
  have hne : S.Nonempty := by
    by_contra h
    apply hp
    refine Or.inl fun i => ?_
    have hi : i ∉ S := fun hi => h ⟨i, hi⟩
    rw [hS] at hi
    omega
  by_cases hcard : S.card ≤ 2
  · refine ⟨slowANimAfter p S, fourStackAfter_is_move p S hne hcard hpos, Or.inl fun i => ?_⟩
    by_cases hi : i ∈ S
    · have := (hS i).mp hi
      simp only [slowANimAfter, hi, ite_true]
      omega
    · have : p i % 2 ≠ 1 := fun h => hi ((hS i).mpr h)
      simp only [slowANimAfter, hi, ite_false]
      omega
  by_cases hall : S = Finset.univ
  · obtain ⟨i, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4)) p
      Finset.univ_nonempty
    have hodd (j : Fin 4) : p j % 2 = 1 := (hS j).mp (hall ▸ Finset.mem_univ j)
    have hi : 0 < p i := by have := hodd i; omega
    refine ⟨slowANimAfter p {i}, fourStackAfter_is_move p {i} (by simp) (by simp)
      (by simpa using hi), Or.inr ⟨i, ?_, ?_⟩⟩
    · simp only [slowANimAfter, Finset.mem_singleton, ite_true]
      have := hodd i
      omega
    · intro j hj
      have hle := hmin j (Finset.mem_univ j)
      simp only [slowANimAfter, Finset.mem_singleton, hj, ite_true, ite_false]
      exact ⟨hodd j, by omega⟩
  · obtain ⟨e, he⟩ : ∃ e, e ∉ S := by
      by_contra! h
      exact hall (Finset.eq_univ_of_forall h)
    have hodd (i : Fin 4) (hi : i ≠ e) : p i % 2 = 1 := by
      apply (hS i).mp
      by_contra hiS
      have hsub : S ⊆ (Finset.univ.erase e).erase i := by
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hj), Finset.mem_erase.mpr
          ⟨fun h => he (h ▸ hj), Finset.mem_univ j⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩),
        Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin] at hle
      omega
    have heven : p e % 2 = 0 := by rw [hS] at he; omega
    -- If the even stack is not strictly shortest, choose a shortest odd stack and play on both.
    obtain ⟨i, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4)) p
      Finset.univ_nonempty
    have hle (j : Fin 4) := hmin j (Finset.mem_univ j)
    have hi : i ≠ e := by
      rintro rfl
      apply hp
      exact Or.inr ⟨i, heven, fun j hj => ⟨hodd j hj, by
        have := hle j
        have := hodd j hj
        omega⟩⟩
    have hiOdd := hodd i hi
    have hiPos : 0 < p i := by omega
    have hePos : 0 < p e := by have := hle e; omega
    let T : Finset (Fin 4) := {i, e}
    have hT : ∀ j ∈ T, 0 < p j := by
      simpa only [T, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] using
        And.intro hiPos hePos
    refine ⟨slowANimAfter p T, fourStackAfter_is_move p T (by simp [T]) (by simp [T, hi]) hT,
      Or.inr ⟨i, ?_, ?_⟩⟩
    · simp only [slowANimAfter, T, Finset.mem_insert, Finset.mem_singleton, true_or, ite_true]
      omega
    · intro j hj
      by_cases hje : j = e
      · subst j
        simp only [slowANimAfter, T, Finset.mem_insert, Finset.mem_singleton, hj, or_true, true_or,
          ite_true]
        have := hle e
        omega
      · have := hle j
        have := hodd j hje
        simp only [slowANimAfter, T, Finset.mem_insert, Finset.mem_singleton, hj, hje, false_or,
          ite_false, true_or, ite_true]
        omega

/-- **P-positions of Slow $\{1,2\}$-Nim on four stacks.** In Slow $A$-Nim with $A = \{1, 2\}$
on four stacks, let $p = (p_0, p_1, p_2, p_3)$ be a position with
$p_0 \le p_1 \le p_2 \le p_3$. Then $p$ is a P-position if and only if either all four stack
heights are even, or $p_0$ is even and $p_1$, $p_2$, $p_3$ are odd.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Theorem 3. -/
public theorem slowANim_one_two_four_isP_iff (p : Fin 4 → ℕ) (hp : Monotone p) :
    SpragueGrundy.IsP (slowANimGame 4 {1, 2}) p ↔
      (∀ i, Even (p i)) ∨ (Even (p 0) ∧ Odd (p 1) ∧ Odd (p 2) ∧ Odd (p 3)) := by
  let G := slowANimGame 4 {1, 2}
  let K : Set (Fin 4 → ℕ) := {x | fourStackKernel x}
  have hP : IsPPositionSet (fun x y => y ∈ G.moves x) {x | SpragueGrundy.IsP G x} := by
    refine ⟨fun x y hx hy => (SpragueGrundy.isP_iff G x).1 hx y hy, ?_⟩
    intro x hx
    change ¬ SpragueGrundy.IsP G x at hx
    rw [SpragueGrundy.isP_iff] at hx
    simpa only [Set.mem_ofPred_eq, not_forall, exists_prop, not_not] using hx
  have hK : IsPPositionSet (fun x y => y ∈ G.moves x) K :=
    ⟨fun _ _ => fourStackKernel_no_move, fourStackKernel_has_move⟩
  have heq := Set.ext_iff.mp (hP.eq (SpragueGrundy.wfRel G) hK) p
  change SpragueGrundy.IsP G p ↔ fourStackKernel p at heq
  rw [heq]
  simp only [fourStackKernel, Nat.even_iff, Nat.odd_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨e, he, h⟩
    have he₀ : e = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hp (Fin.zero_le e))) (h 0 (Ne.symm hn)).2
    subst e
    exact ⟨he, (h 1 (by decide)).1, (h 2 (by decide)).1, (h 3 (by decide)).1⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    refine ⟨0, h₀, fun i hi => ?_⟩
    have hle := hp (Fin.zero_le i)
    fin_cases i <;> simp_all <;> omega

end MetaMathlibExt
