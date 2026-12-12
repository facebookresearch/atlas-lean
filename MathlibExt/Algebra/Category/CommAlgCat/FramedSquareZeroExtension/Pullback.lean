/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackKernel
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaseHom

/-!
# Framed square-zero extensions under arbitrary base pullback

For a k-algebra map f : S′→S, the literal fiber E×_S S′ is an extension of S′ by M with
its scalar action restricted along f. The first-coordinate framing and its multiplication
law construct the canonical kernel action through the cotangent module of the projection.
The first algebra projection gives an actual base-relative framed map to the original
extension, with the identity coefficient morphism into the native restricted module.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S S' : CommAlgCat.{u} k}
variable {M : ModuleCat.{u} ↥S}

/-- The actual base pullback with its native restricted coefficient module. -/
def basePullback (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    FramedSquareZeroExtension S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M) :=
  ofAdditiveFraming (M := (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    (e.basePullbackProj f) (e.basePullbackProj_surjective f)
    (e.basePullbackKernel_sqZero f) (e.basePullbackKernelAddEquiv f)
    (e.basePullbackKernelAddEquiv_smul f)

/-- The extending algebra is the literal compatible-pair fiber. -/
@[simp]
theorem basePullback_E (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    (e.basePullback f).E = e.basePullbackRing f := rfl

/-- The projection of the constructed extension is the second algebra coordinate. -/
@[simp]
theorem basePullback_proj (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    (e.basePullback f).proj = e.basePullbackProj f := rfl

/-- Its actual kernel is the kernel of the second coordinate projection. -/
@[simp]
theorem basePullback_ker (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    (e.basePullback f).ker = projectionKernel (e.basePullbackProj f) := rfl

/-- The constructed coefficient framing is the original framing of the first coordinate. -/
@[simp]
theorem basePullback_kerIso (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (x : ↥(projectionKernel (e.basePullbackProj f))) :
    (e.basePullback f).kerIso x = e.kerIso (e.basePullbackKernelFst f x) := rfl

/-- Lifting an original kernel element with zero second coordinate retains its framing. -/
@[simp]
theorem basePullback_kerIso_lift (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (i : ↥e.ker) : (e.basePullback f).kerIso (e.basePullbackKernelLift f i) = e.kerIso i := by
  rw [basePullback_kerIso]
  exact congrArg e.kerIso (Subtype.ext rfl)

/-- The inverse coefficient framing is the original inverse framing paired with zero. -/
@[simp]
theorem basePullback_kerIso_symm_val (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (m : ((ModuleCat.restrictScalars f.hom.toRingHom).obj M).carrier) :
    ((e.basePullback f).kerIso.symm m).val.val = ((e.kerIso.symm m).val, 0) :=
  e.basePullbackKernelAddEquiv_symm_val f m

/-- First projection gives the actual framed extension map over f with restricted identity. -/
def basePullbackToOriginal (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    BaseHom f (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) (e.basePullback f) e where
  hom := e.basePullbackFst f
  comm := e.basePullback_comm f
  frame x hx := by
    let y : ↥(projectionKernel (e.basePullbackProj f)) := x
    have hy : (e.basePullbackFst f).hom y.val ∈ e.ker := hx
    change (show M.carrier from e.kerIso ⟨(e.basePullbackFst f).hom y.val, hy⟩) =
      (show M.carrier from (e.basePullback f).kerIso y)
    have h : (⟨(e.basePullbackFst f).hom y.val, hy⟩ : ↥e.ker) =
        e.basePullbackKernelFst f y := Subtype.ext rfl
    exact (congrArg e.kerIso h).trans (e.basePullback_kerIso f y).symm

/-- The canonical base-relative algebra map is the actual first-coordinate projection. -/
@[simp]
theorem basePullbackToOriginal_hom (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    (e.basePullbackToOriginal f).hom = e.basePullbackFst f := rfl

end CommAlgCat.FramedSquareZeroExtension
