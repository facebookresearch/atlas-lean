/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Balanced words with unknown orientation and polarity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.2, pp. 132–133. Vadhan defines fixed-length words and aligned Hamming
distance. The orientation-polarity report classification is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BalancedOrientationReportOrbits
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- **Orientation and polarity reports of two mirror-aligned halves.** The two
sets record the one positions in the first half and in the second half read backwards.
Reversal interchanges the sets; polarity reversal complements both of them.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.2, pp. 132–133. Vadhan defines binary words and aligned Hamming
distance. The two global report transformations are specified here. -/
def reports (s t : Finset I) : Finset (Finset I × Finset I) := {(s,t),(t,s),(sᶜ,tᶜ),(tᶜ,sᶜ)}

/-- **Exceptional report multiplicities among balanced binary words.** For a
nonempty finite half of size $n$, all four reports are distinct except in two disjoint
cases: equal halves or opposite halves, each giving two reports. A balanced word has
exactly $n$ ones across its two halves. There are $2^n$ balanced words with opposite
halves; equal halves contribute $\binom{n}{n/2}$ if $n$ is even and zero if it is odd.
The counts are of original words, not of orbits of words.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.2, pp. 132–133. The source introduces fixed-length words. The report
classification and the counts under balance are proved here. -/
theorem sizes :
    let n := Fintype.card I
    let exc := (univ : Finset (Finset I × Finset I)).filter (fun p ↦
       p.1.card+p.2.card=n ∧ (reports p.1 p.2).card=2)
    (∀ s t : Finset I,(reports s t).card=if s=t ∨ s=tᶜ then 2 else 4) ∧
      exc.card=2^n+(if n%2=0 then n.choose (n/2) else 0) := by
  classical
  intro n exc
  have nc (s : Finset I) : s ≠ sᶜ := by
    intro e; let i : I := Classical.arbitrary I
    have eq := congrArg (fun S : Finset I ↦ i ∈ S) e; simp only [mem_compl] at eq; tauto
  have size (s t : Finset I) : (reports s t).card=if s=t ∨ s=tᶜ then 2 else 4 := by
    by_cases e : s=t
    · subst t; simp [reports,nc s]
    · by_cases f : s=tᶜ
      · subst s; simp [reports,nc t,Ne.symm (nc t)]
      · have a : sᶜ ≠ t := by intro h; apply f; simpa using congrArg (fun z : Finset I ↦ zᶜ) h
        have b : sᶜ ≠ tᶜ := by simpa using e
        simp [reports,e,f,b,Ne.symm e,Ne.symm a,Ne.symm b,nc s,nc t]
  let A := (univ : Finset (Finset I)).image (fun s ↦ (s,sᶜ))
  let X := (univ : Finset (Finset I)).filter (fun s ↦ s.card+s.card=n)
  let B := X.image (fun s ↦ (s,s))
  have eq : exc=A ∪ B := by
    ext p; rcases p with ⟨s,t⟩; simp only [exc,mem_filter,mem_univ,true_and,mem_union,A,B,mem_image,
      Prod.mk.injEq,X,size]; constructor
    · rintro ⟨bal,small⟩; by_cases eq : s=t
      · right; subst t; exact ⟨s,bal,rfl,rfl⟩
      · have co : s=tᶜ := by by_contra no; simp [eq,no] at small
        left; refine ⟨s,rfl,?_⟩; rw [co,compl_compl]
    · rintro (⟨a,rfl,rfl⟩|⟨a,bal,rfl,rfl⟩)
      · simp [n,card_compl,card_le_univ]
      · simp [bal]
  have dis : Disjoint A B := by
    apply disjoint_left.mpr; rintro _ ha hb; obtain ⟨s,_,rfl⟩ := mem_image.mp ha
    obtain ⟨t,_,h⟩ := mem_image.mp hb; exact nc s ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2)
  have count : X.card=if n%2=0 then n.choose (n/2) else 0 := by
    by_cases even : n%2=0
    · have eq : X=(univ : Finset I).powersetCard (n/2) := by ext s; simp [X,mem_powersetCard]; omega
      simp [eq,even,n]
    · have eq : X=∅ := by ext s; simp [X]; omega
      simp [eq,even]
  refine ⟨size,?_⟩; rw [eq,card_union_of_disjoint dis]; dsimp only [A,B]
  rw [card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),card_image_of_injective _
    (fun _ _ h ↦ congrArg Prod.fst h),card_univ,Fintype.card_finset,count]

end MathlibExt.InformationTheory.BalancedOrientationReportOrbits
