/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Ordered introduction of letters under substitutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed words and substitution distance, pp. 132–134. Vadhan counts differing coordinates of
a received word. The first-occurrence constraint and weighted anchor optimum are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FirstAppearanceAnchorRepair
open Finset

/-- **Anchored introduction of ordered letters.** The nominated anchor of letter
$j$ is an occurrence of $j$ and no earlier position uses $j$. Its strict order relative
to the other anchors specifies the intended first-appearance order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed words and substitution distance, pp. 132–134. Vadhan models a word by indexed
symbol coordinates. This ordered first-appearance constraint is defined here. -/
def anchored {n m : ℕ} (f : Fin m → Fin n) (w : Fin n → Fin m) :=
  StrictMono f ∧ (∀ j,w (f j)=j) ∧ ∀ i,f (w i) ≤ i

/-- **Anchor cost is the exact substitution price.** Given a finite nonempty word
on a finite nonempty ordered alphabet, charge a nonnegative integer cost at each changed
position. Every letter must occur, with its first use in the prescribed order. For any
strictly increasing anchors starting at the first site, the mandatory edits are precisely
incorrect letters at anchors and letters seen before their own anchors elsewhere. Their
cost is attained without changing any other position. A feasible budget is therefore exactly
one that pays this charge for some anchor schedule. Feasibility at some budget requires and
suffices that the word be at least as long as its alphabet.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed words and substitution distance, pp. 132–134. Vadhan uses symbol substitutions and
Hamming distance. This first-appearance decoding model and sharp anchor cost are proved here. -/
theorem optimum (n m : ℕ) [NeZero n] [NeZero m] (x : Fin n → Fin m) (price : Fin n → ℕ) :
    let dist := fun (y : Fin n → Fin m) ↦ ∑ i,if x i=y i then 0 else price i
    let ok := fun f : Fin m → Fin n ↦ StrictMono f ∧ f 0=0
    let bad := fun (f : Fin m → Fin n) i ↦ (∃ j,f j=i ∧ x i≠j) ∨ i < f (x i)
    let fee := fun (f : Fin m → Fin n) ↦ ∑ i,if bad f i then price i else 0
    (∀ f,ok f → IsLeast {z : ℕ | ∃ y,anchored f y ∧ dist y=z} (fee f)) ∧
      (∀ b,(∃ f y,anchored f y ∧ dist y ≤ b) ↔ ∃ f,ok f ∧ fee f ≤ b) ∧
      ((∃ (f : Fin m → Fin n) (y : Fin n → Fin m),anchored f y) ↔ m ≤ n) := by
  classical
  intro dist ok bad fee
  have start {f : Fin m → Fin n} {y} (h : anchored f y) : f 0=0 := by
    have le := (h.1.monotone (Fin.zero_le (y 0))).trans (h.2.2 0)
    exact le_antisymm le (Fin.zero_le _)
  have best (f : Fin m → Fin n) (valid : ok f) :
      IsLeast {z : ℕ | ∃ y,anchored f y ∧ dist y=z} (fee f) := by
    let out := fun i : Fin n ↦ if ex : ∃ j,f j=i then ex.choose else if f (x i) ≤ i then x i else 0
    have own j : out (f j)=j := by
      have ex : ∃ z,f z=f j := ⟨j,rfl⟩
      dsimp only [out]; rw [dite_eq_left ex]; exact valid.1.injective ex.choose_spec
    have safe : anchored f out := by
      refine ⟨valid.1,own,?_⟩; intro i; dsimp [out]; split_ifs with ex le
      · exact ex.choose_spec.le
      · exact le
      · rw [valid.2]; exact Fin.zero_le _
    have must (y : Fin n → Fin m) (h : anchored f y) i (wrong : bad f i) : x i≠y i := by
      rintro eq; rcases wrong with ⟨j,rfl,ne⟩|early
      · exact ne (eq.trans (h.2.1 j))
      · rw [eq] at early; exact early.not_ge (h.2.2 _)
    have same i (good : ¬bad f i) : out i=x i := by
      dsimp [out]; split_ifs with ex le
      · by_contra ne; exact good (Or.inl ⟨ex.choose,ex.choose_spec,Ne.symm ne⟩)
      · rfl
      · exact (good (Or.inr (lt_of_not_ge le))).elim
    refine ⟨⟨out,safe,?_⟩,?_⟩
    · apply sum_congr rfl; intro i _; by_cases b : bad f i
      · simp [b,must out safe i b]
      · simp [b,same i b]
    · rintro z ⟨y,valid,rfl⟩; apply sum_le_sum; intro i _; by_cases b : bad f i
      · simp [b,must y valid i b]
      · simp [b]
  refine ⟨best,?_,?_⟩
  · intro b; constructor
    · rintro ⟨f,y,h,le⟩; have valid : ok f := ⟨h.1,start h⟩
      exact ⟨f,valid,((best _ valid).2 ⟨y,h,rfl⟩).trans le⟩
    · rintro ⟨f,h,le⟩; obtain ⟨y,hy,eq⟩ := (best _ h).1; exact ⟨f,y,hy,eq ▸ le⟩
  · constructor
    · rintro ⟨f,y,h⟩; simpa using Fintype.card_le_of_injective f h.1.injective
    · intro size; let f := fun j : Fin m ↦ (⟨j.val,j.isLt.trans_le size⟩ : Fin n)
      have valid : ok f := ⟨fun _ _ h ↦ h,rfl⟩; obtain ⟨y,h,_⟩ := (best _ valid).1; exact ⟨f,y,h⟩

end MathlibExt.InformationTheory.FirstAppearanceAnchorRepair
