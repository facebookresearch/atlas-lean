/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Dividing one unit of concealment among card faces -/

@[expose] public section
namespace MathlibExt.GameTheory.TwoFaceConcealment
open Finset

/-- **Chance of a miss against a fixed guess after silence.**
Among finitely many faces, face $i$ is drawn with probability $p_i$. It stays concealed with
probability $b_i$ conditional on that face;
otherwise it is shown and identified. On silence, guessing $j$ misses precisely the
concealed draws of other faces. A randomized guess averages these miss probabilities.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, concerns worst-case
payoffs in matrix games. The conditional concealment budget and guesses are specified here. -/
def miss {I : Type*} [Fintype I] [DecidableEq I] (p b : I → ℝ) (j : I) :=
  ∑ i ∈ univ.erase j, p i * b i

/-- **The best unit concealment budget is shared between exactly two faces.**
There are finitely many faces, at least one. Let the hiding player choose both the face lottery
and nonnegative concealment chances summing to one. Some guess holds the miss probability to at most
one quarter. The
player guarantees one quarter against *every* guess exactly when both allocations put
one half on the same two distinct faces and zero elsewhere. Thus spreading protection
evenly across three or more faces is not optimal although it increases the number of
possible hidden labels. A pair attains the bound whenever two labels are available.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, defines safety against
opposing choices. The concentration and uniqueness up to the pair are proved here. -/
theorem concentrate {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (p b : I → ℝ)
    (np : ∀ i, 0 ≤ p i) (nb : ∀ i, 0 ≤ b i) (pm : ∑ i, p i = 1) (bm : ∑ i, b i = 1) :
    (∃ j, miss p b j≤1 / 4) ∧ ((∀ j, 1 / 4≤miss p b j) ↔ ∃ a d : I, a≠d ∧
      ∀ i, p i=(if i=a ∨ i=d then 1 / 2 else 0) ∧ b i=p i) := by
  classical
  let m := fun i => (p i + b i) / 2
  have nn i : 0≤m i := by dsimp [m]; linarith only [np i, nb i]
  have total : ∑ i, m i=1 := by dsimp [m]; rw [← sum_div, sum_add_distrib, pm, bm]; norm_num
  obtain ⟨j, _, top⟩ := univ.exists_max_image m univ_nonempty
  let S := univ.erase j; let M := m j
  have rest : (∑ i ∈ S, m i)=1 - M := by
    have z := sum_erase_add univ m (mem_univ j); rw [total] at z; linarith
  have gap i : 0≤M * m i - p i * b i := by
    have hi := mul_nonneg (sub_nonneg.mpr (top i (mem_univ i))) (nn i)
    dsimp [M, m] at hi ⊢; nlinarith only [hi, sq_nonneg (p i - b i)]
  have ident : (∑ i ∈ S, (M * m i - p i * b i))=M * (1 - M) - miss p b j := by
    rw [sum_sub_distrib,← mul_sum, rest]; rfl
  have non := sum_nonneg (s := S) (fun i _ => gap i)
  rw [ident] at non
  refine ⟨⟨j, by nlinarith only [non, sq_nonneg (M - 1 / 2)]⟩, ?_⟩; constructor
  · intro safe; have win := safe j
    have half : M=1 / 2 := by
      by_contra ne; nlinarith only [non, win, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    have sat : (∑ i ∈ S, (M * m i - p i * b i))=0 := by rw [ident, half]; rw [half] at non; linarith
    have tight i (hi : i ∈ S) : M * m i - p i * b i=0 := by
      have z := single_le_sum (f := fun i => M * m i - p i * b i) (fun i _ => gap i) hi
      rw [sat] at z; exact le_antisymm z (gap i)
    have equal i (hi : i ∈ S) : p i=b i := by
      have e := tight i hi; have v := mul_nonneg (sub_nonneg.mpr (top i (mem_univ i))) (nn i)
      by_contra ne; dsimp [M, m] at e v
      nlinarith only [e, v, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    have av i (hi : i ∈ S) : m i=p i := by dsimp [m]; rw [equal i hi]; ring
    have binary i (hi : i ∈ S) : p i=0 ∨ p i=M := by
      have e := tight i hi; rw [av i hi,← equal i hi] at e
      have z : p i * (p i - M)=0 := by linarith only [e]
      rcases mul_eq_zero.mp z with a|a
      · exact Or.inl a
      · exact Or.inr (sub_eq_zero.mp a)
    have pos : 0<∑ i ∈ S, m i := by rw [rest, half]; norm_num
    obtain ⟨d, hd, pd⟩ : ∃ i ∈ S, m i≠0 := by
      by_contra! h; have z := sum_eq_zero h; linarith only [pos, z]
    have dd : p d=M := (binary d hd).resolve_left (by rw [av d hd] at pd; exact pd)
    have md : m d=M := (av d hd).trans dd
    have rem : (∑ i ∈ S.erase d, m i)=0 := by
      have v := sum_erase_add S m hd; rw [md, rest, half] at v; linarith
    have jp : p j=b j := by
      have eq : (∑ i ∈ S, p i)=∑ i ∈ S, b i := sum_congr rfl (fun i hi => equal i hi)
      have a := sum_erase_add univ p (mem_univ j); have z := sum_erase_add univ b (mem_univ j)
      change (∑ i ∈ S, p i) + p j=_ at a; change (∑ i ∈ S, b i) + b j=_ at z
      linarith only [eq, a, z, pm, bm]
    have pj : p j=1 / 2 := by dsimp [M, m] at half; linarith only [half, jp]
    have dj : d≠j := (mem_erase.mp hd).1
    refine ⟨j, d, Ne.symm dj, ?_⟩; intro i; by_cases ij : i=j
    · subst i; simp [pj, jp.symm]
    · have ins : i ∈ S := mem_erase.mpr ⟨ij, mem_univ _⟩; refine ⟨?_, (equal i ins).symm⟩
      by_cases di : i=d
      · subst i; simp [dd, half]
      · have z := single_le_sum (f := m) (fun i _ => nn i) (mem_erase.mpr ⟨di, ins⟩)
        rw [rem, av i ins] at z; simp [ij, di, le_antisymm z (np i)]
  · rintro ⟨a, d, ne, shape⟩ j
    obtain ⟨i, hi, eq⟩ : ∃ i : I, i≠j ∧ (i=a ∨ i=d) := by
      by_cases v : a=j
      · exact ⟨d, by simpa only [← v] using Ne.symm ne, Or.inr rfl⟩
      · exact ⟨a, v, Or.inl rfl⟩
    have z := single_le_sum (f := fun i => p i * b i) (fun i _ => mul_nonneg (np i) (nb i))
        (mem_erase.mpr ⟨hi, mem_univ i⟩)
    change p i * b i≤miss p b j at z
    rw [(shape i).2, (shape i).1, ite_eq_left eq] at z; linarith only [z]

end MathlibExt.GameTheory.TwoFaceConcealment
