/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyCokernelNaturality

/-!
# Actual right images of the left exact-homology kernel

For the two actual comparisons `L=F_H` and `R=G_H`, the restricted map
`ker L → H_G` is `R` on the original source vector. The right-coordinate class
map to the joint cokernel has exactly this restricted image as kernel. Both
directions use actual common-source witnesses; no exactness is inherited merely
by restricting a full native map. The joint prerequisites are frozen private
source until their independent FIRST and Root publication become actual.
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

/-- **The actual right exact homology map restricts to the original left kernel.**
For coefficient ring `A`, actual `F:C→D`, `G:C→E`, native `r:X ⊂ Y`, and
original `S,m`, the linear map is `G_H` after the native inclusion of `ker F_H`.

Source: actual raw exact homology maps and native kernel-submodule inclusion.
-/
def jointExactHomologyRightKernelMap :
    (exactCoefficientHomologyLinearMap F r S m).ker →ₗ[A]
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) :=
  (exactCoefficientHomologyLinearMap G r S m).comp
    (exactCoefficientHomologyLinearMap F r S m).ker.subtype

/-- **The actual residual image retains right images of original left-kernel vectors.**
For coefficient ring `A`, actual `F,G,r,S,m`, this is the native range of the
restricted right map, not the range of the unrestricted right comparison.

Source: actual original left-kernel restriction and native linear-map range.
-/
def jointExactHomologyRightKernelImage : Submodule A
    ((coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :=
  (jointExactHomologyRightKernelMap F G r S m).range

/-- **Residual image membership is an actual source lift killed by the left comparison.**
For coefficient ring `A`, actual `F,G,r,S,m,y`, membership means an original
source homology vector `h` has `F_H(h)=0` and `G_H(h)=y` simultaneously.

Source: the actual restricted right map and its original native range witnesses.
-/
theorem jointExactHomologyRightKernelImage_mem_iff
    (y : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    y ∈ jointExactHomologyRightKernelImage F G r S m ↔
      ∃ h : (coefficientHomologyFunctor r m).obj S,
        exactCoefficientHomologyLinearMap F r S m h = 0 ∧
          exactCoefficientHomologyLinearMap G r S m h = y := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h.val, h.property, hh⟩
  · rintro ⟨h, hf, hg⟩
    exact ⟨⟨h, hf⟩, hg⟩

/-- **Actual right homology vectors give their zero-left-coordinate joint cokernel class.**
For coefficient ring `A`, actual `F,G,r,S,m`, the native linear map sends
`y` to the original class of `(0,y)` modulo the one actual joint comparison image.

Source: native product linear map and quotient by the actual original joint range.
-/
def jointExactHomologyRightClassMap :
    (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) →ₗ[A]
    (((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) :=
  (jointExactHomologyLinearMap F G r S m).range.mkQ.comp
    ((0 : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) →ₗ[A]
      (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F))).prod
        (LinearMap.id))

/-- **The actual right class map retains its original zero-left-coordinate representative.**
For coefficient ring `A`, actual `F,G,r,S,m,y`, its native quotient value is `[(0,y)]`.

Source: actual original product injection and native quotient projection.
-/
theorem jointExactHomologyRightClassMap_apply
    (y : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyRightClassMap F G r S m y = Submodule.Quotient.mk (0, y) := rfl

/-- **Zero right class is an actual common-source witness with zero left image.**
For coefficient ring `A`, actual `F,G,r,S,m,y`, the zero criterion means one
source vector `h` satisfies `F_H(h)=0` and `G_H(h)=y` in the actual target worlds.

Source: native joint image-quotient zero criterion and original product coordinates.
-/
theorem jointExactHomologyRightClassMap_zero_iff
    (y : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyRightClassMap F G r S m y = 0 ↔
      ∃ h : (coefficientHomologyFunctor r m).obj S,
        exactCoefficientHomologyLinearMap F r S m h = 0 ∧
          exactCoefficientHomologyLinearMap G r S m h = y := by
  rw [jointExactHomologyRightClassMap_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  · rintro ⟨h, hf, hg⟩
    exact ⟨h, Prod.ext hf hg⟩

/-- **The actual right class-map kernel is the restricted right image of the left kernel.**
For coefficient ring `A`, actual `F,G,r,S,m`, the native submodule equality is
`ker(y↦[(0,y)]) = G_H(ker F_H)`, proved with actual original source lifts.

Source: the original right-class zero witness and earned restricted-image membership.
-/
theorem jointExactHomologyRightClassMap_kernel :
    (jointExactHomologyRightClassMap F G r S m).ker =
      jointExactHomologyRightKernelImage F G r S m := by
  apply Submodule.ext
  intro y
  exact (jointExactHomologyRightClassMap_zero_iff F G r S m y).trans
    (jointExactHomologyRightKernelImage_mem_iff F G r S m y).symm

/-- **Two original lifts with the same actual left image differ by a right residual image.**
For coefficient ring `A`, actual `F,G,r,S,m,h,h'`, equality `F_H(h)=F_H(h')`
puts `G_H(h)-G_H(h')` in the actual restricted right image, using the source difference.

Source: native actual left/right linear subtraction and the earned original kernel restriction.
-/
theorem jointExactHomologyRightKernelImage_sub_mem
    (h h' : (coefficientHomologyFunctor r m).obj S)
    (hh : exactCoefficientHomologyLinearMap F r S m h =
      exactCoefficientHomologyLinearMap F r S m h') :
    exactCoefficientHomologyLinearMap G r S m h -
      exactCoefficientHomologyLinearMap G r S m h' ∈
        jointExactHomologyRightKernelImage F G r S m := by
  apply (jointExactHomologyRightKernelImage_mem_iff F G r S m _).mpr
  refine ⟨h - h', ?_, ?_⟩
  · rw [map_sub, hh, sub_self]
  · exact map_sub _ _ _

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
