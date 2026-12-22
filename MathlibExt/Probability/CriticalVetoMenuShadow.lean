/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Veto threshold for a hidden sampling menu

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan samples a sequence of addresses using a seed. Here each
seed selects a menu, a slot may disappear, and the decoder observes only the named output masses.
-/

@[expose] public section
namespace MathlibExt.Probability.CriticalVetoMenuShadow
open Finset

/-- **Named output of a menu after a veto.** The surviving labels of a finite
menu are equiprobable. If none survive, no named output is recorded. The veto
may include labels outside the menu.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan describes sampling addresses from a seed. The finite menu
with a veto and a possible empty output is defined here. -/
noncomputable def named {I : Type*} [DecidableEq I] (S B : Finset I) (i : I) :=
  if i∈S\B then 1/((S\B).card:ℝ) else 0

private theorem row {I : Type*} [DecidableEq I] (S B : Finset I) (i : I) (spos : S.Nonempty) :
    named S B i-(∑ j∈S,named (S.erase j) B i)/(S.card:ℝ)=
      if S\B={i} then 1/(S.card:ℝ) else 0 := by
  classical
  let T := S\B; have size : 0<(S.card:ℝ) := by exact_mod_cast spos.card_pos
  have erased j : S.erase j\B=T.erase j := by ext x; simp [T]; tauto
  by_cases hi : i∈T
  · have one : T.card=1 ↔ T={i} := by
      refine ⟨fun h ↦ (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simp [h])).symm,?_⟩
      intro eq; rw [eq,card_singleton]
    have lit j (hj : j∈T) : named (S.erase j) B i=if j=i then 0 else 1/((T.card-1:ℕ):ℝ) := by
      unfold named; rw [erased,card_erase_of_mem hj]; by_cases eq : j=i <;> simp [eq,hi,Ne.symm]
    have off j (hj : j∈S\T) : named (S.erase j) B i=1/(T.card:ℝ) := by
      have no := (mem_sdiff.mp hj).2; unfold named; rw [erased,erase_eq_of_notMem no,ite_eq_left hi]
    have sumLit : (∑ j∈T,named (S.erase j) B i)=((T.card-1:ℕ):ℝ)*(1/((T.card-1:ℕ):ℝ)) := by
      rw [←sum_erase_add _ _ hi,lit i hi,ite_eq_left rfl,add_zero]
      have h j (hj : j∈T.erase i) :=
        (lit j (mem_of_mem_erase hj)).trans (ite_eq_right (mem_erase.mp hj).1)
      rw [sum_congr rfl h,sum_const,card_erase_of_mem hi,nsmul_eq_mul]
    have split := sum_sdiff (s₁:=T) (s₂:=S) (f:=fun j ↦ named (S.erase j) B i) sdiff_subset
    rw [sumLit,sum_congr rfl off,sum_const,card_sdiff_of_subset (show T⊆S from sdiff_subset),
      nsmul_eq_mul] at split
    have bound : T.card≤S.card := card_le_card sdiff_subset
    change (if i∈T then 1/(T.card:ℝ) else 0)-_=if T={i} then _ else _
    rw [ite_eq_left hi,←split,Nat.cast_sub bound]; by_cases single : T={i}
    · rw [ite_eq_left single,one.mpr single]; push_cast; field_simp; ring
    · have diff : 0<T.card-1 := by
        have := card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
        have := mt one.mp single; omega
      have nz : ((T.card-1:ℕ):ℝ)≠0 := by exact_mod_cast diff.ne'
      rw [ite_eq_right single,mul_one_div_cancel nz]
      have p : 0<(T.card:ℝ) := by
          exact_mod_cast card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
      field_simp; ring
  · have missing : T≠{i} := fun eq ↦ hi (eq ▸ mem_singleton_self _)
    have zero j : named (S.erase j) B i=0 := by unfold named; rw [erased]; simp [hi]
    change (if i∈T then _ else _)-_=if T={i} then _ else _; simp [hi,missing,zero]

/-- **The first detectable veto budget recovers every hidden menu mass.**
Every menu in a finite family has the same positive size $k+1$. Give the menus
arbitrary real weights (a probability law in the sampling interpretation).
Compare a named output before and after deleting one uniform slot from each
menu before the veto. For fewer than $k$ vetoes no output mass changes. For a
menu $R$ in the family, veto all but any one specified label of $R$. Its output
loss is exactly the weight of $R$ divided by $k+1$, including when that weight
is zero. Thus the recovery does not require observing empty runs or their seeds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines a sampler by its seeded outputs. The sharp veto
threshold and recovery from the named-output loss are proved here. -/
theorem recover {I : Type*} [DecidableEq I] (C : Finset (Finset I)) (w : Finset I → ℝ)
    (k : ℕ) (fixed : ∀ S ∈ C, S.card = k + 1) :
    let loss := fun B i ↦ ∑ S∈C,w S*(named S B i-(∑ j∈S,named (S.erase j) B i)/(S.card:ℝ))
    (∀ B : Finset I,B.card<k → ∀ i,loss B i=0) ∧
      ∀ R∈C,∀ i∈R,loss (R.erase i) i=w R/(k+1) := by
  classical
  intro loss; have pos S (h : S∈C) : S.Nonempty := card_pos.mp (by rw [fixed S h]; omega)
  constructor
  · intro B small i; apply sum_eq_zero; intro S hs; rw [row _ _ _ (pos S hs)]
    have no : S\B≠{i} := by
      intro e; have t := card_sdiff_add_card_inter S B; rw [e,card_singleton,fixed S hs] at t
      have := card_le_card (inter_subset_right (s₁:=S) (s₂:=B)); omega
    simp [no]
  · intro R hr i hi
    have fits S (hs : S∈C) : S\R.erase i={i} ↔ S=R := by
      constructor
      · intro z; apply eq_of_subset_of_card_le _ (by rw [fixed R hr,fixed S hs])
        intro j hj
        by_contra no
        have h : j∈S\R.erase i := mem_sdiff.mpr ⟨hj,fun a ↦ no (mem_of_mem_erase a)⟩
        rw [z,mem_singleton] at h; exact no (h ▸ hi)
      · rintro rfl; ext j; simp; grind
    dsimp only [loss]; rw [sum_eq_single_of_mem R hr]
    · rw [row _ _ _ (pos R hr),ite_eq_left ((fits R hr).mpr rfl),
        fixed R hr,Nat.cast_add,Nat.cast_one]; ring
    · intro S hs ne; rw [row _ _ _ (pos S hs),ite_eq_right (mt (fits S hs).mp ne),mul_zero]

end MathlibExt.Probability.CriticalVetoMenuShadow
