/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Exact three-reference Hamming shell intersections

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming distances and received words, pp. 132–134. Vadhan discusses substitution distance
and common noisy reports. The exact shell tests and parametrization of the feasible block counts
are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ExactThreeReferenceShells
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Binary disagreement types.** Encode a candidate by the sites at which it flips
the first reference. Two masks give the positions at which the other references differ
from the first. Distances to them are the sizes of the corresponding symmetric differences.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming distances and received words, pp. 132–134. Vadhan measures symbol disagreements.
The flip-set coordinates used here specialize this distance to the binary alphabet. -/
def dist (u v : Finset I) := (u \ v).card+(v \ u).card

private theorem blocks [Fintype I] (A B u v w z : Finset I)
    (su : u ⊆ A ∩ B) (sv : v ⊆ A \ B) (sw : w ⊆ B \ A) (sz : z ⊆ (A ∪ B)ᶜ) :
    let U := u ∪ v ∪ w ∪ z
    U ∩ (A ∩ B)=u ∧ U ∩ (A \ B)=v ∧ U ∩ (B \ A)=w ∧ U ∩ (A ∪ B)ᶜ=z := by
  intro U
  have inv (i : I) := And.intro (@su i) (And.intro (@sv i) (And.intro (@sw i) (@sz i)))
  refine ⟨?_,?_,?_,?_⟩ <;> ext i <;> have h := inv i <;>
    simp only [U,mem_union,mem_inter,mem_sdiff,mem_compl] at h ⊢ <;> tauto

/-- **Exact feasibility of a triple of shell radii.** On a finite coordinate set,
let $A,B$ be the flip masks of two references relative to the first. A received word with
exact distances $a,b,c$ and exactly $t$ flips in the intersection exists precisely when
the two radius equations have overlap counts $x,y$ and the four induced block counts fit.
All quantities are integers; the doubled equations enforce parity even at empty blocks.
Each feasible $t$ is attained with those exact distances, not merely with smaller ones.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming distances and received words, pp. 132–134. Vadhan uses Hamming distance for
received reports. The four-block integer feasibility criterion for exact shells is proved here.
-/
theorem shells [Fintype I] (A B : Finset I) (a b c t : ℕ) :
    (∃ U : Finset I,U.card=a ∧ dist U A=b ∧ dist U B=c ∧ (U ∩ (A ∩ B)).card=t) ↔
      ∃ x y : ℕ,2*x+b=a+A.card ∧ 2*y+c=a+B.card ∧ t≤x ∧ t≤y ∧
        t≤(A ∩ B).card ∧ x-t≤(A \ B).card ∧ y-t≤(B \ A).card ∧
        x+y≤a+t ∧ a+t-x-y≤(A ∪ B)ᶜ.card := by
  classical
  have id (U V : Finset I) : dist U V+2*(U ∩ V).card=U.card+V.card := by
    have h := card_sdiff_add_card_inter U V; have g := card_sdiff_add_card_inter V U
    rw [inter_comm V U] at g; dsimp [dist]; omega
  let C := A ∩ B; let X := A \ B; let Y := B \ A; let Z := (A ∪ B)ᶜ
  have data (U : Finset I) : U.card=(U ∩ C).card+(U ∩ X).card+(U ∩ Y).card+(U ∩ Z).card ∧
      (U ∩ A).card=(U ∩ C).card+(U ∩ X).card ∧ (U ∩ B).card=(U ∩ C).card+(U ∩ Y).card := by
    have split (V W : Finset I) : V.card=(V ∩ W).card+(V \ W).card := by
      have h := card_sdiff_add_card_inter V W; omega
    have e1 := split U A; have e2 := split (U ∩ A) B; have e3 := split (U \ A) B
    have e4 := split (U ∩ B) A
    have aa : (U ∩ A) ∩ B=U ∩ C := by ext; simp [C]
    have bb : (U ∩ A) \ B=U ∩ X := by ext; simp [X,and_assoc]
    have cc : (U \ A) ∩ B=U ∩ Y := by ext; simp [Y]; tauto
    have dd : (U \ A) \ B=U ∩ Z := by ext; simp [Z]; tauto
    have ee : (U ∩ B) ∩ A=U ∩ C := by ext; simp [C]; tauto
    have ff : (U ∩ B) \ A=U ∩ Y := by ext; simp [Y,and_assoc]
    rw [aa,bb] at e2; rw [cc,dd] at e3; rw [ee,ff] at e4; omega
  constructor
  · rintro ⟨U,h0,h1,h2,h3⟩; refine ⟨(U ∩ A).card,(U ∩ B).card,?_⟩
    have a1 := id U A; have a2 := id U B; have h := data U; change (U ∩ C).card=t at h3
    have lim (V : Finset I) := card_le_card (inter_subset_right (s₁ := U) (s₂ := V))
    have s1 := lim X; have s2 := lim Y; have s3 := lim C; have s4 := lim Z
    change _ ∧ _ ∧ _ ∧ _ ∧ t≤C.card ∧ _≤X.card ∧ _≤Y.card ∧ _ ∧ _≤Z.card; omega
  · rintro ⟨x,y,xa,ya,tx,ty,tc,xx,yy,sum,zz⟩
    obtain ⟨u,su,cu⟩ := exists_subset_card_eq tc; obtain ⟨v,sv,cv⟩ := exists_subset_card_eq xx
    obtain ⟨w,sw,cw⟩ := exists_subset_card_eq yy; obtain ⟨z,sz,cz⟩ := exists_subset_card_eq zz
    let U := u ∪ v ∪ w ∪ z
    obtain ⟨ue,ve,we,ze⟩ := blocks A B u v w z su sv sw sz
    change U ∩ C=u at ue; change U ∩ X=v at ve; change U ∩ Y=w at we; change U ∩ Z=z at ze
    have h := data U; rw [ue,ve,we,ze,cu,cv,cw,cz] at h
    have a1 := id U A; have a2 := id U B
    refine ⟨U,?_,?_,?_,(congrArg Finset.card ue).trans cu⟩ <;> omega

end MathlibExt.InformationTheory.ExactThreeReferenceShells
