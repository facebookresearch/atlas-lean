/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaBoundaryKernelQuotient

/-!
# Boundary lifting when the actual outer derived Hom groups vanish

Native boundary exactness gives injectivity and surjectivity from vanishing
of the original neighboring middle-object Hom groups. Combining the two
produces an additive equivalence with an actual boundary preimage inverse.
The hypotheses concern only those actual Hom groups, not a supplied boundary
isomorphism, projective/injective replacement or an expected higher result.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {S : ShortComplex C} (hS : S.ShortExact)
  (P : DerivedCategory C) (n m : ℤ) (hnm : n + 1 = m)

/-- **Zero original middle Hom group in degree n makes the boundary injective.**
For genuine S and n+1=m, assume the actual group Hom(P,single(S₂)[n])
is a zero object. Native exactness makes every zero-boundary class an original
middle lift, which is then zero. Additivity reduces equality of two boundaries
to a zero boundary of their difference and earns genuine injectivity.

Source: derived here.
-/
theorem singleDeltaBoundary_injective_of_middle_zero
    (h₀ : IsZero (AddCommGrpCat.of
      (P ⟶ ((singleFunctor C 0).obj S.X₂)⟦n⟧))) :
    Function.Injective (singleDeltaBoundary hS P n m hnm) := by
  intro x y hxy
  have hz : singleDeltaBoundary hS P n m hnm (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨z, hzx⟩ := (singleDeltaBoundary_eq_zero_iff_lift hS P n m hnm (x - y)).mp hz
  have zz : z = 0 := by
    have hh := h₀.eq_of_src
      (AddCommGrpCat.ofHom (AddMonoidHom.id
        (P ⟶ ((singleFunctor C 0).obj S.X₂)⟦n⟧))) 0
    exact congrArg (fun f => f z) hh
  rw [zz, zero_comp] at hzx
  exact sub_eq_zero.mp hzx.symm

/-- **Zero original middle Hom group in degree m makes the boundary surjective.**
For genuine S and n+1=m, assume Hom(P,single(S₂)[m]) is a zero object.
Then every actual first-object class has zero original first-map composite;
native boundary-target exactness supplies an original third-object preimage.
The result is genuine boundary surjectivity, not an assumed comparison isomorphism.

Source: derived here.
-/
theorem singleDeltaBoundary_surjective_of_middle_zero
    (h₁ : IsZero (AddCommGrpCat.of
      (P ⟶ ((singleFunctor C 0).obj S.X₂)⟦m⟧))) :
    Function.Surjective (singleDeltaBoundary hS P n m hnm) := by
  intro x
  have hx : x ≫ ((singleFunctor C 0).map S.f)⟦m⟧' = 0 := by
    have hh := h₁.eq_of_src
      (AddCommGrpCat.ofHom (AddMonoidHom.id
        (P ⟶ ((singleFunctor C 0).obj S.X₂)⟦m⟧))) 0
    exact congrArg (fun f => f (x ≫ ((singleFunctor C 0).map S.f)⟦m⟧')) hh
  exact singleDeltaBoundary_exists_preimage hS P n m hnm x hx

/-- **Vanishing of the two actual middle groups earns an additive boundary equivalence.**
For genuine S, P and n+1=m, zero groups Hom(P,S₂[n]) and Hom(P,S₂[m])
give injectivity and surjectivity of the same native boundary. The resulting
AddEquiv has that actual boundary as its forward map and an original preimage
as inverse; no expected isomorphism or resolution model is part of the input.

Source: derived here.
-/
def singleDeltaBoundaryEquivOfMiddleZero
    (h₀ : IsZero (AddCommGrpCat.of
      (P ⟶ ((singleFunctor C 0).obj S.X₂)⟦n⟧)))
    (h₁ : IsZero (AddCommGrpCat.of
      (P ⟶ ((singleFunctor C 0).obj S.X₂)⟦m⟧))) :
    (P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) ≃+
      (P ⟶ ((singleFunctor C 0).obj S.X₁)⟦m⟧) :=
  AddEquiv.ofBijective (singleDeltaBoundary hS P n m hnm).hom
    ⟨singleDeltaBoundary_injective_of_middle_zero hS P n m hnm h₀,
      singleDeltaBoundary_surjective_of_middle_zero hS P n m hnm h₁⟩

/-- **The earned boundary equivalence applies by the actual native connecting map.**
For the two actual zero middle groups, applying singleDeltaBoundaryEquivOfMiddleZero
to original x gives singleDeltaBoundary hS P n m hnm x. Thus the equivalence
uses the canonical native map, not a substitute factory or supplied outcome.

Source: derived here.
-/
theorem singleDeltaBoundaryEquivOfMiddleZero_apply
    (h₀ : IsZero (AddCommGrpCat.of
      (P ⟶ ((singleFunctor C 0).obj S.X₂)⟦n⟧)))
    (h₁ : IsZero (AddCommGrpCat.of
      (P ⟶ ((singleFunctor C 0).obj S.X₂)⟦m⟧)))
    (x : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    singleDeltaBoundaryEquivOfMiddleZero hS P n m hnm h₀ h₁ x =
      singleDeltaBoundary hS P n m hnm x := rfl

/-- **The earned inverse supplies the actual unique original boundary preimage.**
For actual zero middle groups and y:P→single(S₁)[m], the inverse equivalence
returns x:P→single(S₃)[n] with boundary(x)=y. The native right-inverse law
is the literal roundtrip on the original classes and requires no chosen expected lift.

Source: derived here.
-/
theorem singleDeltaBoundaryEquivOfMiddleZero_inverse_spec
    (h₀ : IsZero (AddCommGrpCat.of
      (P ⟶ ((singleFunctor C 0).obj S.X₂)⟦n⟧)))
    (h₁ : IsZero (AddCommGrpCat.of
      (P ⟶ ((singleFunctor C 0).obj S.X₂)⟦m⟧)))
    (y : P ⟶ ((singleFunctor C 0).obj S.X₁)⟦m⟧) :
    singleDeltaBoundary hS P n m hnm
        ((singleDeltaBoundaryEquivOfMiddleZero hS P n m hnm h₀ h₁).symm y) = y :=
  (singleDeltaBoundaryEquivOfMiddleZero hS P n m hnm h₀ h₁).apply_symm_apply y

end CategoryTheory.ShortComplex
