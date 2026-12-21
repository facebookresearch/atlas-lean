/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-!
# Rectangular erasures under additive parity checks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.4–5.5, pp. 160–162. Vadhan describes linear codes and bipartite parity checks.
The rectangular residual-sum model and full completion count are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RectangularCheckCompletionSpace
open Finset
variable {I J G : Type*} [Fintype I] [Fintype J] [AddCommGroup G]

/-- **Rectangular check completion from free cells.** Choose one pivot row and
column, written as `none`. Supply all other entries, the residual row sums, and residual
column sums. The formula fills the border; the pivot row determines the corner. Total
consistency is the only remaining requirement for the pivot column to have its target sum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.4–5.5, pp. 160–162. Vadhan treats additive checks for linear codes. The
rectangular missing patch and its explicit completion are defined here. -/
def fill (r : Option I → G) (c : Option J → G) (h : I → J → G) : Option I → Option J → G
  | some i,some j => h i j
  | some i,none => r (some i)-∑ j,h i j
  | none,some j => c (some j)-∑ i,h i j
  | none,none => r none-∑ j,(c (some j)-∑ i,h i j)

/-- **Consistency and exact list size for rectangular erasures.** Let each row
and column of a nonempty rectangular patch have a prescribed residual sum in a finite
abelian group. There is a completion exactly when the sums over the two margins agree.
Then every assignment to the nonpivot cells extends uniquely and the list size is the
group order to the product of the two nonpivot side lengths. When either length is zero
this gives exactly one candidate. Without compatibility there are no candidates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.4–5.5, pp. 160–162. Vadhan studies linear-coordinate and parity checks. The
finite-group rectangular completion criterion, parameterization and count are proved here. -/
theorem completions [DecidableEq I] [DecidableEq J] [Fintype G] [DecidableEq G]
    (r : Option I → G) (c : Option J → G) :
    let ok := fun H : Option I → Option J → G ↦ (∀ i,(∑ j,H i j)=r i) ∧ ∀ j,(∑ i,H i j)=c j
    let E := (∑ i,r i)=(∑ j,c j)
    ((∃ H,ok H) ↔ E) ∧ (E → ∀ h : I → J → G,∃! H,ok H ∧ ∀ i j,H (some i) (some j)=h i j) ∧
      #{H | ok H}=(if E then (Fintype.card G)^(Fintype.card I*Fintype.card J) else 0) := by
  classical
  intro ok E
  have need H (v : ok H) : E := by
    dsimp [E]; simp_rw [← v.1,← v.2]; exact sum_comm
  have fits (eq : E) (h : I → J → G) : ok (fill r c h) := by
    constructor
    · intro i; cases i <;> rw [Fintype.sum_option] <;> simp [fill]
    · intro j; rw [Fintype.sum_option]; cases j with
      | some j => simp [fill]
      | none =>
        change r none-(∑ j,(c (some j)-∑ i,h i j))+(∑ i,(r (some i)-∑ j,h i j))=c none
        simp_rw [sum_sub_distrib]; rw [sum_comm (f := fun j i ↦ h i j)]
        dsimp [E] at eq; rw [Fintype.sum_option,Fintype.sum_option] at eq; abel_nf at *; grind
  have only H (v : ok H) : H=fill r c (fun i j ↦ H (some i) (some j)) := by
    funext i j; have rows i := v.1 i; have cols j := v.2 j
    simp_rw [Fintype.sum_option] at rows cols
    cases i with
    | some i => cases j with
                | some j => rfl
                | none => dsimp [fill]; exact eq_sub_of_add_eq (rows _)
    | none => cases j with
              | some j => dsimp [fill]; exact eq_sub_of_add_eq (cols _)
              | none =>
                dsimp [fill]; have h j := eq_sub_of_add_eq (cols (some j))
                simp_rw [← h]; exact eq_sub_of_add_eq (rows none)
  by_cases eq : E
  · let e : (I → J → G) ≃ {H // ok H} :=
      {toFun := fun h ↦ ⟨fill r c h,fits eq h⟩,invFun := fun H i j ↦ H.1 (some i) (some j),
       left_inv := fun _ ↦ rfl,right_inv := fun H ↦ Subtype.ext (only H.1 H.2).symm}
    refine ⟨⟨fun ⟨H,v⟩ ↦ need H v,fun _ ↦ ⟨fill r c 0,fits eq _⟩⟩,?_,?_⟩
    · intro _ h; refine ⟨fill r c h,⟨fits eq h,fun _ _ ↦ rfl⟩,?_⟩
      rintro H ⟨v,copy⟩; have id := only H v; simpa only [copy] using id
    · rw [ite_eq_left eq,← Fintype.card_subtype,← Fintype.card_congr e]
      simp [← pow_mul,Nat.mul_comm]
  · have empty : ∀ H,¬ok H := fun H h ↦ eq (need H h)
    exact ⟨⟨fun ⟨H,v⟩ ↦ need H v,False.elim ∘ eq⟩,fun h ↦ (eq h).elim,by simp [eq,empty]⟩

end MathlibExt.InformationTheory.RectangularCheckCompletionSpace
