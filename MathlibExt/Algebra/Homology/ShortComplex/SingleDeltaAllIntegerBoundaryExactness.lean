/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaEndpointCharts
public import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# All-integer exact boundary maps of the original single triangle

For genuine short exact S in an abelian C, its native single triangle is
distinguished. For an arbitrary derived object P, additive Coyoneda supplies
the actual all-integer boundary Hom(P,S₃[n])→Hom(P,S₁[m]) when n+1=m.
Its formula is composition by native singleδ shifted by n, followed by the
native shift-add comparison. Three exactness positions give concrete lifting
criteria without projective, injective or vanishing hypotheses.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite

namespace CategoryTheory.ShortComplex

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
  (P : DerivedCategory C) (n m : ℤ) (hnm : n + 1 = m)

/-- **The original native single triangle has its actual all-integer additive boundary.**
For genuine S, arbitrary derived P and integers n,m with n+1=m, use
(preadditiveCoyoneda.obj(op P)).homologySequenceδ on hS.singleTriangle.
The map sends Hom(P,single(S₃)[n]) to Hom(P,single(S₁)[m]) with native
shift-add comparison and no projective model or boundary outcome premise.

Source: derived here.
-/
def singleDeltaBoundary :
    ((preadditiveCoyoneda.obj (op P)).shift n).obj hS.singleTriangle.obj₃ ⟶
      ((preadditiveCoyoneda.obj (op P)).shift m).obj hS.singleTriangle.obj₁ :=
  (preadditiveCoyoneda.obj (op P)).homologySequenceδ hS.singleTriangle n m hnm

/-- **The all-integer boundary is the original singleδ with its native shift-add factor.**
For x:P→single(S₃)[n], the actual boundary equals x;δS[n];a⁻¹,
where a is shiftFunctorAdd'(1,n,m). The hypothesis n+1=m determines a;
no additional minus sign or shifted derived comparison is removed.

Source: derived here.
-/
theorem singleDeltaBoundary_apply
    (x : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    singleDeltaBoundary hS P n m hnm x =
      x ≫ hS.singleδ⟦n⟧' ≫
        (shiftFunctorAdd' (DerivedCategory C) 1 n m (by omega)).inv.app
          ((singleFunctor C 0).obj S.X₁) :=
  preadditiveCoyoneda_homologySequenceδ_apply hS.singleTriangle n m hnm x

/-- **An original source square intertwines the two all-integer boundaries.**
For actual φ:S→T and genuine hS,hT, the native single-triangle morphism
gives shifted endpoint maps. The boundary of x composed with single(φ₁)[m]
equals the boundary of x;single(φ₃)[n], for arbitrary derived P and n+1=m.

Source: derived here.
-/
theorem singleDeltaBoundary_naturality (φ : S ⟶ T)
    (x : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    singleDeltaBoundary hS P n m hnm x ≫
        ((singleFunctor C 0).map φ.τ₁)⟦m⟧' =
      singleDeltaBoundary hT P n m hnm
        (x ≫ ((singleFunctor C 0).map φ.τ₃)⟦n⟧') := by
  have h := (preadditiveCoyoneda.obj (op P)).homologySequenceδ_naturality
    (hS.singleTriangle.map hT φ) n m hnm
  exact congrArg (fun f => f x) h.symm

/-- **The first boundary exactness position supplies lifts from the original third object.**
For x:P→single(S₁)[m] whose composite with single(S.f)[m] is zero,
there exists z:P→single(S₃)[n] with boundary(z)=x. This is native
Coyoneda exactness at the boundary target for the genuine original triangle.

Source: derived here.
-/
theorem singleDeltaBoundary_exists_preimage
    (x : P ⟶ ((singleFunctor C 0).obj S.X₁)⟦m⟧)
    (hx : x ≫ ((singleFunctor C 0).map S.f)⟦m⟧' = 0) :
    ∃ z : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧,
      singleDeltaBoundary hS P n m hnm z = x := by
  have he := (preadditiveCoyoneda.obj (op P)).homologySequence_exact₁
    hS.singleTriangle hS.singleTriangle_distinguished n m hnm
  rw [ShortComplex.ab_exact_iff] at he
  exact he x hx

/-- **The second exactness position lifts original middle-object classes into the first.**
For x:P→single(S₂)[n] killed by single(S.g)[n], native exactness of
hS.singleTriangle gives y:P→single(S₁)[n] with y;single(S.f)[n]=x.
No vanishing or chosen resolution is needed, and n is any integer.

Source: derived here.
-/
theorem singleDeltaBoundary_middle_lift
    (x : P ⟶ ((singleFunctor C 0).obj S.X₂)⟦n⟧)
    (hx : x ≫ ((singleFunctor C 0).map S.g)⟦n⟧' = 0) :
    ∃ y : P ⟶ ((singleFunctor C 0).obj S.X₁)⟦n⟧,
      y ≫ ((singleFunctor C 0).map S.f)⟦n⟧' = x := by
  have he := (preadditiveCoyoneda.obj (op P)).homologySequence_exact₂
    hS.singleTriangle hS.singleTriangle_distinguished n
  rw [ShortComplex.ab_exact_iff] at he
  exact he x hx

/-- **Zero original boundary is precisely the obstruction to an actual middle-object lift.**
For z:P→single(S₃)[n], boundary(z)=0 iff z=y;single(S.g)[n] for
some y:P→single(S₂)[n]. The forward implication is native boundary-source
exactness and the reverse is the native zero composite into δ.

Source: derived here.
-/
theorem singleDeltaBoundary_eq_zero_iff_lift
    (z : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    singleDeltaBoundary hS P n m hnm z = 0 ↔
      ∃ y : P ⟶ ((singleFunctor C 0).obj S.X₂)⟦n⟧,
        y ≫ ((singleFunctor C 0).map S.g)⟦n⟧' = z := by
  constructor
  · intro hz
    have he := (preadditiveCoyoneda.obj (op P)).homologySequence_exact₃
      hS.singleTriangle hS.singleTriangle_distinguished n m hnm
    rw [ShortComplex.ab_exact_iff] at he
    exact he z hz
  · rintro ⟨y, rfl⟩
    have he := (preadditiveCoyoneda.obj (op P)).comp_homologySequenceδ
      hS.singleTriangle hS.singleTriangle_distinguished n m hnm
    exact congrArg (fun f => f y) he

/-- **Native boundary images are killed by the shifted original first map.**
For z:P→single(S₃)[n], boundary(z);single(S.f)[m]=0. This is the
original distinguished-triangle zero composite at the boundary target, not
an assumed exactness or higher-degree vanishing statement.

Source: derived here.
-/
theorem singleDeltaBoundary_comp_first
    (z : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    singleDeltaBoundary hS P n m hnm z ≫ ((singleFunctor C 0).map S.f)⟦m⟧' = 0 := by
  have he := (preadditiveCoyoneda.obj (op P)).homologySequenceδ_comp
    hS.singleTriangle hS.singleTriangle_distinguished n m hnm
  exact congrArg (fun f => f z) he

/-- **Every shifted original target-kernel class is exactly a native boundary image.**
For x:P→single(S₁)[m], its original first-map composite is zero iff
x=boundary(z) for some original third-object z in degree n. Native exactness
and the preceding zero composite give this all-integer image/kernel criterion.

Source: derived here.
-/
theorem singleDeltaBoundary_image_iff
    (x : P ⟶ ((singleFunctor C 0).obj S.X₁)⟦m⟧) :
    x ≫ ((singleFunctor C 0).map S.f)⟦m⟧' = 0 ↔
      ∃ z : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧,
        singleDeltaBoundary hS P n m hnm z = x := by
  constructor
  · exact singleDeltaBoundary_exists_preimage hS P n m hnm x
  · rintro ⟨z, rfl⟩
    exact singleDeltaBoundary_comp_first hS P n m hnm z

end CategoryTheory.ShortComplex
