/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Distance shells of systematic symbol aliasing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.2, pp. 132–133. Vadhan defines Hamming distance on fixed positions. Here
errors are tied across all occurrences of one source symbol; the exact shell count is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SymbolAliasErrorShells
open Finset
variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]

/-- **Systematic one-symbol alias.** Every occurrence of the selected source symbol
is reported as the destination symbol. Other positions are not touched. Unlike an arbitrary
substitution pattern, all equal occurrences of the source change together.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.2, pp. 132–133. Vadhan defines words on a common alphabet and Hamming
distance. The systematic one-way alias channel is introduced here. -/
def aliasWord (x : I → A) (p : A × A) (i : I) := if x i=p.1 then p.2 else x i

/-- **Positive-distance reports reveal the frequency histogram.** Fix a word on
finitely many positions over a finite alphabet of size $q$. Among the distinct possible
reports from one ordered alias, the number at positive Hamming distance $k$ is $q-1$ times
the number of symbols occurring exactly $k$ times. Thus for $q\ge2$ the observed shell
size determines that histogram entry by division. Unused source symbols, identity aliases
and the unchanged report do not contribute to positive shells.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.2, pp. 132–133. Vadhan defines Hamming distance by the fraction of
unequal positions. These unnormalized distance shells refer to the given systematic channel, not
to unrestricted Hamming balls. -/
theorem shells (x : I → A) (k : ℕ) (hk : 0 < k) :
    let freq := fun a ↦ #{i | x i=a}; let dist := fun y : I → A ↦ #{i | y i ≠ x i}
    let reports := (univ.image (aliasWord x)).filter (fun y ↦ dist y=k)
    let bins := #{a | freq a=k}; let q := Fintype.card A
    reports.card=bins*(q-1) ∧ (2 ≤ q → reports.card/(q-1)=bins) := by
  classical
  intro freq dist reports bins q
  let P := univ.filter (fun p : A × A ↦ freq p.1=k ∧ p.2 ≠ p.1)
  have d (a b : A) : dist (aliasWord x (a,b))=if b=a then 0 else freq a := by
    by_cases eq : b=a
    · subst b; simp [dist,aliasWord]; grind
    · rw [ite_eq_right eq]; dsimp [dist,freq]; congr 1; ext i
      by_cases e : x i=a <;> simp [aliasWord,eq,e]
  have image : reports=P.image (aliasWord x) := by
    ext y; constructor
    · intro hy; obtain ⟨ha,hd⟩ := mem_filter.mp hy; obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp ha
      rw [d] at hd; by_cases e : b=a
      · simp_all
      · exact mem_image.mpr ⟨⟨a,b⟩,mem_filter.mpr ⟨mem_univ _,by simpa [e] using hd,e⟩,rfl⟩
    · intro hy; obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hy; obtain ⟨f,e⟩ := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),by simpa [d,e] using f⟩
  have inj : Set.InjOn (aliasWord x) ↑P := by
    rintro ⟨a,b⟩ hp ⟨u,v⟩ hq eq
    obtain ⟨f,ne⟩ := (mem_filter.mp hp).2
    have nz : (univ.filter (fun i : I ↦ x i=a)).Nonempty := by
      apply card_pos.mp; change 0 < freq a; rw [show freq a=k from f]; exact hk
    obtain ⟨i,hit⟩ := nz; have xi := (mem_filter.mp hit).2; have h := congrFun eq i
    have au : a=u := by by_contra e; exact ne (by simpa [aliasWord,xi,e] using h)
    subst u; have bv : b=v := by simpa [aliasWord,xi] using h
    simp [bv]
  have card : P.card=bins*(q-1) := by
    rw [show P.card=∑ a : A,∑ b : A,if freq a=k ∧ b ≠ a then 1 else 0 by
      dsimp [P]; rw [card_filter,Fintype.sum_prod_type]]
    have row a : (∑ b : A,if freq a=k ∧ b ≠ a then 1 else 0)=if freq a=k then q-1 else 0 := by
      by_cases e : freq a=k
      · simp only [e,true_and,ite_true]; rw [← card_filter]
        have sets : univ.filter (fun b ↦ b ≠ a)=univ.erase a := by ext; simp
        rw [sets,card_erase_of_mem (mem_univ a),card_univ]
      · simp [e]
    simp_rw [row]; rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  have size : reports.card=bins*(q-1) := by rw [image,card_image_of_injOn inj,card]
  exact ⟨size,fun h ↦ by rw [size,Nat.mul_div_cancel _ (by omega)]⟩

end MathlibExt.InformationTheory.SymbolAliasErrorShells
