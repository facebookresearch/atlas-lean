/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologySecondaryKernelChart

/-!
# Local left lifts and the actual secondary class

A target pair with zero actual primary class gives a native primary-kernel
vector. Any one local left lift computes its earned secondary residual class.
Secondary zero is exactly a shared original source lift, and a left-killed
right correction constructs that shared lift explicitly. No global left
surjectivity or family of left cycle lifts occurs in these statements.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **An actual primary-zero target pair gives its native original primary-kernel class.**
For coefficient ring `A`, actual `F,G,r,S,m,p`, the supplied predicate is
membership of this particular original joint class in the native primary kernel.

Source: actual primary projection and native primary-kernel subtype.
-/
def jointExactHomologyPrimaryKernelClass
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)))
    (hp : jointExactHomologyPrimaryProjection F G r S m (Submodule.Quotient.mk p) = 0) :
    (jointExactHomologyPrimaryProjection F G r S m).ker :=
  ⟨Submodule.Quotient.mk p, hp⟩

/-- **Any local actual left lift computes the earned secondary residual class.**
For coefficient ring `A`, actual `F,G,r,S,m,p,h`, `F_H(h)=p.1` gives the
formula `[p.2-G_H(h)]` for the secondary class of this actual primary-zero pair.

Source: earned secondary inclusion identity and original local residual representative formula.
-/
theorem jointExactHomologySecondaryClass_of_lift
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)))
    (hp : jointExactHomologyPrimaryProjection F G r S m (Submodule.Quotient.mk p) = 0)
    (h : (coefficientHomologyFunctor r m).obj S)
    (hh : exactCoefficientHomologyLinearMap F r S m h = p.1) :
    jointExactHomologySecondaryClass F G r S m
        (jointExactHomologyPrimaryKernelClass F G r S m p hp) =
      Submodule.Quotient.mk (p.2 - exactCoefficientHomologyLinearMap G r S m h) := by
  apply jointExactHomologyResidualInclusion_injective F G r S m
  rw [jointExactHomologySecondaryClass_inclusion, jointExactHomologyResidualInclusion_mk]
  exact (jointExactHomologyRightClassMap_of_lift F G r S m p h hh).symm

/-- **Secondary zero on an actual primary-zero target pair is one shared original source lift.**
For coefficient ring `A`, actual `F,G,r,S,m,p`, the pair is first placed in its
actual primary kernel; secondary zero then means one source vector has both target coordinates.

Source: earned secondary zero criterion and native original joint image-quotient representatives.
-/
theorem jointExactHomologySecondaryClass_local_zero_iff
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)))
    (hp : jointExactHomologyPrimaryProjection F G r S m (Submodule.Quotient.mk p) = 0) :
    jointExactHomologySecondaryClass F G r S m
        (jointExactHomologyPrimaryKernelClass F G r S m p hp) = 0 ↔
      ∃ h : (coefficientHomologyFunctor r m).obj S,
        exactCoefficientHomologyLinearMap F r S m h = p.1 ∧
          exactCoefficientHomologyLinearMap G r S m h = p.2 := by
  rw [jointExactHomologySecondaryClass_zero_iff]
  change (Submodule.Quotient.mk p :
    ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  · rintro ⟨h, hf, hg⟩
    exact ⟨h, Prod.ext hf hg⟩

/-- **A local left lift reduces secondary zero to an actual left-killed right correction.**
For coefficient ring `A`, actual `F,G,r,S,m,p,h`, the left lift `F_H(h)=p.1`
reduces shared lifting to a source vector `k` with `F_H(k)=0` and `G_H(k)=p.2-G_H(h)`.

Source: earned local secondary formula and actual restricted right-image witnesses.
-/
theorem jointExactHomologySecondaryClass_local_correction_iff
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)))
    (hp : jointExactHomologyPrimaryProjection F G r S m (Submodule.Quotient.mk p) = 0)
    (h : (coefficientHomologyFunctor r m).obj S)
    (hh : exactCoefficientHomologyLinearMap F r S m h = p.1) :
    jointExactHomologySecondaryClass F G r S m
        (jointExactHomologyPrimaryKernelClass F G r S m p hp) = 0 ↔
      ∃ k : (coefficientHomologyFunctor r m).obj S,
        exactCoefficientHomologyLinearMap F r S m k = 0 ∧
          exactCoefficientHomologyLinearMap G r S m k =
            p.2 - exactCoefficientHomologyLinearMap G r S m h := by
  rw [jointExactHomologySecondaryClass_of_lift F G r S m p hp h hh,
    Submodule.Quotient.mk_eq_zero, jointExactHomologyRightKernelImage_mem_iff]

/-- **An actual local left-killed correction constructs the shared source `h+k`.**
For coefficient ring `A`, actual `F,G,r,S,m,p,h,k`, the original left lift and
right residual correction give both target coordinates of the one original source sum.

Source: native actual comparison additivity and original residual subtraction.
-/
theorem jointExactHomologySharedLift_of_local_correction
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)))
    (h k : (coefficientHomologyFunctor r m).obj S)
    (hh : exactCoefficientHomologyLinearMap F r S m h = p.1)
    (hk : exactCoefficientHomologyLinearMap F r S m k = 0)
    (hk' : exactCoefficientHomologyLinearMap G r S m k =
      p.2 - exactCoefficientHomologyLinearMap G r S m h) :
    jointExactHomologyLinearMap F G r S m (h + k) = p := by
  apply Prod.ext
  · change exactCoefficientHomologyLinearMap F r S m (h + k) = p.1
    rw [map_add, hk, add_zero, hh]
  · change exactCoefficientHomologyLinearMap G r S m (h + k) = p.2
    rw [map_add, hk', add_comm, sub_add_cancel]

/-- **All other actual shared source lifts differ by an original joint-kernel vector.**
For coefficient ring `A`, actual `F,G,r,S,m,p,h,h'`, an actual shared lift `h`
makes the shared-lift condition for `h'` exactly membership of `h'-h` in the native joint kernel.

Source: actual original joint comparison linear subtraction and its native kernel membership.
-/
theorem jointExactHomologySharedLift_difference_iff
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)))
    (h h' : (coefficientHomologyFunctor r m).obj S)
    (hh : jointExactHomologyLinearMap F G r S m h = p) :
    jointExactHomologyLinearMap F G r S m h' = p ↔
      h' - h ∈ (jointExactHomologyLinearMap F G r S m).ker := by
  change jointExactHomologyLinearMap F G r S m h' = p ↔
    jointExactHomologyLinearMap F G r S m (h' - h) = 0
  rw [map_sub, hh, sub_eq_zero]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
