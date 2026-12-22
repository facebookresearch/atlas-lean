/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # One-period minimax regret with previous expert gaps -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TerminalExpertRegret

open Finset

/-- **Terminal regret certificate.** For any finite index set $I$, real vectors $g$ and $p$ on
$I$, and a real $R$, `Bounds g p R` says that $\sum_j p_j\ell_j-\ell_i-g_i\le R$ for every loss
vector $\ell$ in $[0,1]^I$ and every $i\in I$; it holds vacuously when $I$ is empty. In the
intended special case, $I$ is a nonempty set of experts, $g_i\ge0$ is expert $i$'s accumulated
gap above the best past loss, and $p$ is a probability vector: a final loss vector costs the
learner its $p$-weighted mean, and the left side is the learner's last-round loss relative to
expert $i$, accounting for the head start. The definition itself imposes none of these
conditions.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 18.5.3, p. 324, reduces worst-case
sequential regret to binary losses. The last-round certificate with given gaps is defined here. -/
def Bounds {I : Type*} [Fintype I] (g p : I → ℝ) (R : ℝ) :=
  ∀ l : I → ℝ, (∀ i, l i ∈ Set.Icc (0 : ℝ) 1) → ∀ i, (∑ j, p j * l j) - l i - g i ≤ R

/-- **One loss vector per expert gives the exact tests.** On a finite set of experts let $p$
be a nonnegative probability vector and let $g$ be any table of head starts. To bound final
regret it is necessary and sufficient that $1-g_i-p_i≤R$ for each $i$. The necessary test
for $i$ uses zero loss on that expert and unit loss on all others. This includes a sole expert.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 18.5.3, p. 324, gives a binary reduction.
The smaller set of terminal witnesses and the exact individual constraints are proved here. -/
theorem tests {I : Type*} [Fintype I] (g p : I → ℝ) (pos : ∀ i, 0 ≤ p i) (P : (∑ i, p i) = 1)
    (R : ℝ) : Bounds g p R ↔ ∀ i, 1 - g i - p i ≤ R := by
  classical
  constructor
  · intro h i; let l := fun j => if j=i then (0 : ℝ) else 1
    have e := h l (fun j => by dsimp [l]; split_ifs <;> norm_num [Set.mem_Icc]) i
    have total : (∑ j, p j * l j) = 1 - p i := by
      rw [← sum_erase_add _ _ (mem_univ i)]; simp only [l,↓reduceIte, mul_zero, add_zero]
      have z := sum_erase_add (s := univ) p (mem_univ i)
      have same : (∑ j ∈ univ.erase i, p j * (if j=i then 0 else 1))=∑ j ∈ univ.erase i, p j := by
        apply sum_congr rfl; intro j hj; simp [(mem_erase.mp hj).1]
      rw [same]; linarith
    rw [total] at e; simp [l] at e; linarith
  · intro h l hl i
    have upper := sum_le_sum (s := univ.erase i) (fun j _ =>
      (mul_le_mul_of_nonneg_left (hl j).2 (pos j)).trans_eq (mul_one _))
    have le : p i ≤ 1 := P ▸ single_le_sum (fun i _ => pos i) (mem_univ i)
    have a := sum_erase_add (s := univ) (fun j => p j * l j) (mem_univ i)
    have b := sum_erase_add (s := univ) p (mem_univ i)
    nlinarith [h i, mul_nonneg (sub_nonneg.mpr le) (hl i).1]

/-- **Threshold solution of the final round.** For real nonnegative past gaps on a finite
set, with some gap zero, there is a level $t∈[0,1]$ at which the numbers
$p_i=\max(0,1-g_i-t)$ sum to one. That level is the least possible regret bound, and $p$ is
the only normalized strategy achieving it. Thus sufficiently far behind experts receive zero
probability without requiring every expert initially to be tied.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 18.5.3, p. 324, treats the full sequential
game. The finite threshold construction, its minimax value and uniqueness for a single last
round are proved here. -/
theorem optimal {I : Type*} [Fintype I] (g : I → ℝ) (hg : ∀ i, 0 ≤ g i) (j : I) (hj : g j = 0) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, let p := fun i => max 0 (1 - g i - t)
      (∑ i, p i) = 1 ∧ Bounds g p t ∧
      IsLeast {R : ℝ | ∃ q, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧ Bounds g q R} t ∧
      ∀ q, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 → Bounds g q t → q=p := by
  classical
  let F := fun t : ℝ => ∑ i, max 0 (1 - g i - t)
  have f0 : 1 ≤ F 0 := by
    have h := single_le_sum (s := univ) (fun i _ => le_max_left 0 (1 - g i - 0)) (mem_univ j)
    change _ ≤ F 0 at h; simpa [hj] using h
  have f1 : F 1=0 := by
    apply sum_eq_zero; intro i _; apply max_eq_left; linarith [hg i]
  have continuousF : Continuous F := by dsimp [F]; fun_prop
  obtain ⟨t, ht, eq⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) continuousF.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (F 1) (F 0) from ⟨by rw [f1]; norm_num, f0⟩)
  refine ⟨t, ht, ?_⟩; intro p
  have mass : (∑ i, p i) = 1 := eq
  have pn (i : I) : 0 ≤ p i := le_max_left ..
  have own := (tests g p pn mass t).2 (fun i => by
    have := le_max_right 0 (1 - g i - t); dsimp [p]; linarith)
  have unique (q : I → ℝ) (qn : ∀ i, 0 ≤ q i) (qm : (∑ i, q i) = 1) (qb : Bounds g q t) : q=p := by
    have each (i) : p i ≤ q i := max_le (qn i) (by linarith [(tests g q qn qm t).1 qb i])
    funext i; by_contra ne
    have h := sum_lt_sum (s := univ) (fun k _ => each k)
      ⟨i, mem_univ i, (each i).lt_of_ne (Ne.symm ne)⟩
    linarith
  refine ⟨mass, own,⟨⟨p, pn, mass, own⟩, ?_⟩, unique⟩
  · rintro R ⟨q, qn, qm, qb⟩; by_contra! less
    have eqp := unique q qn qm (fun l hl i => (qb l hl i).trans less.le); subst q
    have nz : ∃ i, 0 < p i := by
      by_contra! h; have z (i : I) := le_antisymm (h i) (pn i); simp [z] at mass
    obtain ⟨i, pi⟩ := nz; have strict : 0 < 1 - g i - t := by simpa [p, lt_max_iff] using pi
    have bind := (tests g p pn mass R).1 qb i
    change 1 - g i - max 0 (1 - g i - t) ≤ R at bind; rw [max_eq_right strict.le] at bind; linarith

end MathlibExt.GameTheory.TerminalExpertRegret
