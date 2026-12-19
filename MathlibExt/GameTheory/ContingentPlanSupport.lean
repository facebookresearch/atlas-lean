/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Sparse contingent plans for two alternative decision nodes -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ContingentPlanSupport

open Finset

/-- **Number of distinct pure plans used by a two-node lottery.** An opponent chooses
which of two separate decision nodes is reached. The first action is binary; at the other
node action $i$ has prescribed positive mass $p_i$. A joint plan distribution assigns
mass $x_i$ to the plan choosing one and $i$, and $p_i-x_i$ to the plan choosing zero and
$i$. Its support counts exactly the positive cells in these two rows. The sum of the
$x_i$ is the required probability of choosing one; correlation between unreached actions
is not observed in play.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.2.6, p. 121, defines realization
equivalence. This two-node support count is defined here. -/
def supportSize {I : Type*} [Fintype I] (p x : I → ℝ) :=
  (univ.filter fun i => 0 < x i).card + (univ.filter fun i => x i < p i).card

/-- **Minimum number of pure contingent plans.** Let $n$ be the number of actions of the
second node, all with positive probabilities summing to one, and $a$ the prescribed first
node probability of one. The least support of a joint law with these marginals is $n$ if
some subset of second-node masses sums to $a$ and $n+1$ otherwise. An optimum splits at most
one second-node action between the two binary decisions. This includes $a=0$ and $a=1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 6.2.8, p. 121, concerns realization
equivalence under perfect recall. The two-node minimum support dichotomy is proved here. -/
theorem minimum {I : Type*} [Fintype I] (p : I → ℝ) (pos : ∀ i, 0 < p i)
    (unit : (∑ i, p i) = 1) (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    let fit := fun x : I → ℝ => (∀ i, x i ∈ Set.Icc 0 (p i)) ∧ (∑ i, x i)=a
    let exactSum := ∃ S : Finset I, (∑ i ∈ S, p i)=a
    IsLeast {m : ℕ | ∃ x, fit x ∧ supportSize p x=m}
      (if exactSum then Fintype.card I else Fintype.card I + 1) := by
  classical
  intro fit exactSum
  let cut := fun x : I → ℝ => univ.filter fun i => 0 < x i ∧ x i < p i
  have size (x) (f : fit x) : supportSize p x=Fintype.card I + (cut x).card := by
    dsimp [supportSize, cut]; simp only [card_filter,← sum_add_distrib]
    rw [← card_univ (α := I), card_eq_sum_ones univ,← sum_add_distrib]
    apply sum_congr rfl; intro i _; have h := pos i; have hx := f.1 i; split_ifs <;> grind
  have minBound (x) (f : fit x) : Fintype.card I ≤ supportSize p x := by rw [size _ f]; omega
  by_cases ex : exactSum
  · rw [ite_eq_left ex]; obtain ⟨S, sum⟩ := ex
    let x := fun i => if i ∈ S then p i else 0
    have f : fit x := ⟨fun i => by dsimp [x]; split_ifs <;> simp [(pos i).le],
      by simpa [x] using sum⟩
    refine ⟨⟨x, f, ?_⟩, ?_⟩
    · rw [size _ f]; have empty : cut x=∅ := by ext i; simp [cut, x]; split_ifs <;> simp
      simp [empty]
    · rintro _ ⟨y, fy, rfl⟩; exact minBound y fy
  · rw [ite_eq_right ex]
    let P := univ.powerset.filter fun S : Finset I => (∑ i ∈ S, p i) ≤ a
    have ep : (∅ : Finset I) ∈ P := by simpa [P] using ha.1
    obtain ⟨S, hs, top⟩ := exists_max_image P card ⟨∅, ep⟩
    let t := a-∑ i ∈ S, p i
    have ns : (∑ i ∈ S, p i) ≤ a := (mem_filter.mp hs).2
    have tp : 0<t := sub_pos.mpr (lt_of_le_of_ne ns fun e => ex ⟨S, e⟩)
    have missing : ∃ j, j ∉ S := by
      by_contra! all; have e : S=univ := eq_univ_of_forall all; subst S
      dsimp [t] at tp; rw [unit] at tp; linarith [ha.2]
    obtain ⟨j, out⟩ := missing
    have small : t < p j := by
      by_contra! h; have ok : insert j S ∈ P := by
        simp only [P, mem_filter, mem_powerset, subset_univ, true_and, sum_insert out]
        dsimp [t] at h; linarith
      have z := top _ ok; simp [card_insert_of_notMem out] at z
    let x := fun i => if i ∈ S then p i else if i=j then t else 0
    have fitX : fit x := by
      constructor
      · intro i; dsimp [x]; split_ifs with a b
        · exact ⟨(pos i).le, le_rfl⟩
        · subst i; exact ⟨tp.le, small.le⟩
        · exact ⟨le_rfl, (pos i).le⟩
      · have row i : x i=(if i ∈ S then p i else 0) + (if i=j then t else 0) := by
          dsimp [x]; split_ifs <;> simp_all
        simp_rw [row, sum_add_distrib]; simp [t]
    have one : cut x={j} := by
      ext i; by_cases e : i=j
      · subst i; simp [cut, x, out, tp, small]
      · by_cases v : i ∈ S <;> simp [cut, x, e, v]
    refine ⟨⟨x, fitX, by rw [size _ fitX, one, card_singleton]⟩, ?_⟩
    rintro _ ⟨y, fy, rfl⟩; rw [size _ fy]
    suffices (cut y).Nonempty by have h := this.card_pos; omega
    by_contra! no; apply ex; let A := univ.filter fun i => y i=p i
    refine ⟨A, ?_⟩; rw [← fy.2]; dsimp [A]; rw [sum_filter]; apply sum_congr rfl
    intro i _; have h := fy.1 i; have nw : i ∉ cut y := by simp [no]
    simp only [cut, mem_filter, mem_univ, true_and] at nw; split_ifs <;> grind

end MathlibExt.GameTheory.ContingentPlanSupport
