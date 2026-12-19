/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Anonymous paired affine address reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan evaluates single affine maps on
a finite field. The unordered two-seed reports, their separation and their correction threshold
are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AnonymousAffineAddressPairs
variable {F : Type*} [Field F]

/-- **Agreement of two anonymous pairs.** Each report keeps both outputs with
multiplicity, but the matching of the first seed to an output can change at each key.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan labels each affine hash
function by its coefficients. Coordinatewise loss of seed labels is defined here. -/
def same {A : Type*} (p q : A × A) :=
  (p.1=q.1 ∧ p.2=q.2) ∨ (p.1=q.2 ∧ p.2=q.1)

/-- **Three distinct clean addresses force a global matching of affine seed pairs.**
Over any field, neither multiplicities nor coinciding output values break identification.
When each candidate pair can disagree with one common anonymous report on at most $t$ keys,
more than $2t+2$ distinct tested keys suffice for the same conclusion. Two different pairs
of affine maps can have identical anonymous outputs at two rational keys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan gives the affine seed family
and the labeled two-point interpolation rule. The anonymous separation and two-list error
guarantee are proved here. -/
theorem separate (A B : (F × F) × (F × F)) :
    let eval := fun (s : F × F) x ↦ s.1*x+s.2
    let read := fun (p : (F × F) × (F × F)) x ↦ (eval p.1 x,eval p.2 x)
    (∀ S : Finset F,(∀ x ∈ S,same (read A x) (read B x)) → 2<S.card → same A B) ∧
      (∀ (S E D : Finset F) (t : ℕ) (R : F → F × F),E.card ≤ t → D.card ≤ t → 2*t+2<S.card →
        (∀ x ∈ S,x∉E → same (read A x) (R x)) → (∀ x ∈ S,x∉D → same (read B x) (R x)) →
        same A B) ∧
      (let V := fun (s : ℚ × ℚ) x ↦ s.1*x+s.2
       let X : (ℚ × ℚ) × (ℚ × ℚ) := ((0,0),(0,1)); let Y : (ℚ × ℚ) × (ℚ × ℚ) := ((1,0),(-1,1))
       ¬same X Y ∧ ∀ x ∈ ({0,1} : Finset ℚ),same (V X.1 x,V X.2 x) (V Y.1 x,V Y.2 x)) := by
  classical
  intro eval read
  have two (u v : F × F) x y (ne : x≠y) (p : eval u x=eval v x) (q : eval u y=eval v y) : u=v := by
    dsimp only [eval] at p q; have slope : u.1=v.1 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr ne); linear_combination p-q
    exact Prod.ext slope (by rw [slope] at p; exact add_left_cancel p)
  have clean (S : Finset F) (ok : ∀ x ∈ S,same (read A x) (read B x)) (many : 2<S.card) :
      same A B := by
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp many
    have u := ok x hx; have v := ok y hy; have w := ok z hz
    dsimp only [same,read] at u v w ⊢
    rcases u with u|u <;> rcases v with v|v <;> rcases w with w|w
    all_goals first
      | exact Or.inl ⟨two _ _ _ _ xy u.1 v.1,two _ _ _ _ xy u.2 v.2⟩
      | exact Or.inl ⟨two _ _ _ _ xz u.1 w.1,two _ _ _ _ xz u.2 w.2⟩
      | exact Or.inl ⟨two _ _ _ _ yz v.1 w.1,two _ _ _ _ yz v.2 w.2⟩
      | exact Or.inr ⟨two _ _ _ _ xy u.1 v.1,two _ _ _ _ xy u.2 v.2⟩
      | exact Or.inr ⟨two _ _ _ _ xz u.1 w.1,two _ _ _ _ xz u.2 w.2⟩
      | exact Or.inr ⟨two _ _ _ _ yz v.1 w.1,two _ _ _ _ yz v.2 w.2⟩
  refine ⟨clean,?_,?_⟩
  · intro S E D t R e d big p q; apply clean (S\(E∪D))
    · intro x hx; obtain ⟨xs,no⟩ := Finset.mem_sdiff.mp hx
      have u := p x xs (fun h ↦ no (Finset.mem_union_left _ h))
      have v := q x xs (fun h ↦ no (Finset.mem_union_right _ h))
      dsimp only [same] at u v ⊢; rcases u with u|u <;> rcases v with v|v <;> grind
    · have h := Finset.card_sdiff_add_card_inter S (E∪D)
      have a := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := E∪D))
      have b := Finset.card_union_le E D; omega
  · intro V X Y; constructor
    · norm_num [same,X,Y]
    · intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> norm_num [same,V,X,Y]

end MathlibExt.Combinatorics.AnonymousAffineAddressPairs
