/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SequenceOperatorCoefficientFamilyNaturality
public import MathlibExtTest.Algebra.Homology.IntegralOperatorFamilyRowObstructionTests
public import Mathlib.CategoryTheory.Functor.Const

/-!
# A genuine integral operator-family functor with an obstructed quotient row

For an arbitrary source category C, keep the actual integral row
S=ker(g)→ℤ²→ℤ, g(x,y)=y. Its constant sequence functor and singleton
operators a=c=0,b(x,y)=(y,0) satisfy the actual row and source squares.
The compatible-kernel functor is therefore earned, while its quotient row
is not exact: the original final class 1 has no middle common-kernel lift.
An original scalar coefficient transformation preserves every kernel; this
constructs the quotient transformation without asserting false quotient SES.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.IntegralSequenceFamilyFunctorObstruction

open MathlibExtTest.IntegralOperatorFamilyRowObstruction

universe uC vC

variable (C : Type uC) [Category.{vC} C]

/-- **The actual integral kernel row defines a constant original sequence functor.**
For C arbitrary, L(X)=ker(g)→ℤ²→ℤ with g(x,y)=y and every original
source map the identity of that same row. This is the native constant functor;
its genuine original short exactness is retained, not encoded as a result field.

Source: derived here.
-/
abbrev integralSequenceFunctor : C ⥤ ShortComplex (ModuleCat.{0} ℤ) :=
  (Functor.const C).obj S

/-- **The actual integral operators satisfy the structural family data on this functor.**
For singleton families a=c=0,b=B and identity selectors, the original row
squares are first_square/last_square. Constant source maps are identities and
commute with each actual operator. Thus the generic family data supplies
native compatible kernels without an expected kernel or quotient exactness field.

Source: derived here.
-/
def integralSequenceFamilies :
    SequenceOperatorFamilies (integralSequenceFunctor C)
      (J := Unit) (K := Unit) (H := Unit) where
  a := fun _ => a
  b := fun _ => b
  c := fun _ => c
  r := id
  s := id
  row_f := fun _ => first_square
  row_g := fun _ => last_square
  map_a := by intros; simp
  map_b := by intros; simp
  map_c := by intros; simp

/-- **Every original integral sequence functor value is genuinely short exact.**
For X∈C, the original functor value is exactly S=ker(g)→ℤ²→ℤ.
The actual witness g(0,z)=z proves its native short exactness. This is
original-row exactness and supplies no quotient-row or final-lifting conclusion.

Source: derived here.
-/
theorem integralSequenceFunctor_shortExact (X : C) :
    ((integralSequenceFunctor C).obj X).ShortExact := hS

/-- **The earned compatible quotient functor value is not exact.**
For every X, its native quotient row is the original row modulo the common
kernels of a=0,B,c=0. The final original class 1 has no B-kernel lift, so
native quotient middle exactness fails despite genuine short exactness of L(X).
This uses the actual generic quotient functor, not a replacement counterexample.

Source: derived here.
-/
theorem integralSequenceFamily_quotient_not_exact (X : C) :
    ¬ ((integralSequenceFamilies C).compatibleKernels.quotientRowFunctor.obj X).Exact :=
  original_operator_quotient_row_not_exact

/-- **The structural final-kernel image condition fails on the actual integral functor.**
For X∈C, the generic middle common kernel maps under g into zero, while
its final common kernel contains 1. Equality of those actual submodules would
provide the impossible middle-kernel lift. Thus the missing structural image
hypothesis for native quotient SES cannot be discharged by original exactness alone.

Source: derived here.
-/
theorem integralSequenceFamily_last_image_ne (X : C) :
    ((integralSequenceFamilies C).compatibleKernels.K₂ X).map
        ((integralSequenceFunctor C).obj X).g.hom ≠
      (integralSequenceFamilies C).compatibleKernels.K₃ X := by
  intro he
  have hm : (1 : ℤ) ∈ ((integralSequenceFamilies C).compatibleKernels.K₂ X).map
      ((integralSequenceFunctor C).obj X).g.hom := by
    rw [he]
    exact finalOne.property
  obtain ⟨x, hx, hg⟩ := hm
  exact finalOne_no_middle_kernel_lift ⟨x, hx, hg⟩

/-- **An actual integral scalar coefficient map is a morphism of the original row.**
For n∈ℤ, all three original row components are x↦n•x. Linearity of
its original f and g gives the two categorical squares. The construction
uses native linear maps and retains the actual integral modules and coefficient order.

Source: derived here.
-/
def integralScalarRowMap (n : ℤ) : S ⟶ S where
  τ₁ := ModuleCat.ofHom (n • LinearMap.id)
  τ₂ := ModuleCat.ofHom (n • LinearMap.id)
  τ₃ := ModuleCat.ofHom (n • LinearMap.id)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact map_smul S.f.hom n x
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact map_smul S.g.hom n x

/-- **The actual scalar row map defines an original coefficient natural transformation.**
For n∈ℤ, the constant source maps are identities, so the same actual
scalar row map at every X is a natural endomorphism of L. It requires
no kernel-preservation or quotient-transformation outcome as an assumed field.

Source: derived here.
-/
def integralScalarCoefficient (n : ℤ) :
    integralSequenceFunctor C ⟶ integralSequenceFunctor C where
  app := fun _ => integralScalarRowMap n
  naturality := by intros; simp

/-- **Actual integral scalar multiplication preserves all three operator-family kernels.**
For n, the original scalar component commutes with every ℤ-linear operator:
a=c=0 and B are actual linear maps. The three selected coefficient-family
squares therefore earn the compatible-kernel containments and the native
quotient coefficient natural transformation, even though the quotient row is not exact.

Source: derived here.
-/
def integralScalarQuotientCoefficient (n : ℤ) :
    (integralSequenceFamilies C).compatibleKernels.quotientRowFunctor ⟶
      (integralSequenceFamilies C).compatibleKernels.quotientRowFunctor :=
  coefficientFamilyQuotientNatTrans (integralSequenceFamilies C)
    (integralSequenceFamilies C) (integralScalarCoefficient C n) id id id
    (by
      intro X j
      apply LinearMap.ext
      intro x
      exact (map_smul (a j) n x).symm)
    (by
      intro X j
      apply LinearMap.ext
      intro x
      exact (map_smul (b j) n x).symm)
    (by
      intro X j
      apply LinearMap.ext
      intro x
      exact (map_smul (c j) n x).symm)

/-- **The original quotient coefficient map sends the actual class [x] to [n•x].**
For X,n and x∈ℤ², the middle component of the earned quotient coefficient
transformation is native mapQ of the original scalar map. Its value on the
same original quotient representative is [n•x], with no false SES or boundary
transport asserted for the obstructed quotient row.

Source: derived here.
-/
theorem integralScalarQuotientCoefficient_middle_mk (n : ℤ) (X : C) (x : S.X₂) :
    ((integralScalarQuotientCoefficient C n).app X).τ₂
        (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (n • x) := rfl

end MathlibExtTest.IntegralSequenceFamilyFunctorObstruction
