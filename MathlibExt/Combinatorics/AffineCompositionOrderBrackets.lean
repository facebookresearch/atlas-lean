/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

/-!
# Order-sensitive measurements of affine address updates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, affine field maps, pp. 64–65. Vadhan uses affine maps for hashing. The order-difference
measurements and complete anchored realization criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AffineCompositionOrderBrackets
variable {F : Type*} [Field F]

/-- **Difference between the two orders of an affine address update pair.** Write
an update with centered slope $u$ and translation $v$ as $x\mapsto(1+u)x+v$. Reversing
the order of two updates cancels the input-dependent term, even for noninvertible updates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, affine field maps, pp. 64–65. Vadhan uses affine field maps for hashing. The
order-difference observable for two such maps is defined here. -/
def bracket (u v U V : F) := u*V-U*v

/-- **Two anchor rows certify an entire table of composition-order discrepancies.**
Over any field choose named anchors with nonzero measured discrepancy. A proposed table
is realizable by affine updates precisely when its two anchor rows have the required
diagonal and reversed-anchor entries and all remaining entries obey the stated determinant
identity. The construction provides a concrete family of updates. With the two anchor seeds
known, their two measured discrepancies against a seed recover both of its coefficients.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, affine field maps, pp. 64–65. Vadhan fits affine maps to field outputs. The anchored
order-difference realization test and the recovery formulas are proved here. -/
theorem realize {I : Type*} (B : I → I → F) (a b : I) (nz : B a b ≠ 0) :
    let fit := fun (u v : I → F) ↦ ∀ i j,B i j=bracket (u i) (v i) (u j) (v j)
    (∀ s t S T x : F,((1+s)*((1+S)*x+T)+t)-((1+S)*((1+s)*x+t)+T)=bracket s t S T) ∧
      ((∃ u v,fit u v) ↔ B a a=0 ∧ B b a= -B a b ∧ B b b=0 ∧
        ∀ i j,B a b*B i j=B i b*B a j-B j b*B a i) ∧
      (∀ u v,fit u v → ∀ i,(u i=(B i b*u a+B a i*u b)/B a b) ∧
        v i=(B i b*v a+B a i*v b)/B a b) := by
  intro fit
  refine ⟨fun s t S T x ↦ by dsimp [bracket]; ring,⟨?_,?_⟩,?_⟩
  · rintro ⟨u,v,h⟩; change ∀ i j,B i j=bracket (u i) (v i) (u j) (v j) at h
    simp only [h,bracket]; refine ⟨?_,?_,?_,?_⟩
    · ring
    · ring
    · ring
    · intro i j; ring
  · rintro ⟨_,_,_,h⟩; refine ⟨fun i ↦ B i b,fun i ↦ B a i/B a b,?_⟩
    intro i j; dsimp only [bracket]; field_simp [nz]; linear_combination h i j
  · intro u v h i; change ∀ i j,B i j=bracket (u i) (v i) (u j) (v j) at h
    constructor <;> apply (eq_div_iff nz).mpr <;> simp only [h,bracket] <;> ring

end MathlibExt.Combinatorics.AffineCompositionOrderBrackets
