/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.BaseHomTorsor
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.Naturality
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.RelativeHomTorsorComposition

/-!
# Literal evaluation and differences of base-relative extension maps

The derivation translation adds the target framing of a source-base derivation
to the original algebra image. The vector difference on a source lift is exactly
the framed difference of the two target images. These statements use arbitrary
base and coefficient maps; neither a splitting nor an algebra structure over the
source base on the original extending algebra is required.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.BaseHom

variable {k : Type v} [CommRing k] {S₀ S₁ : CommAlgCat.{u} k}
  {M₀ : ModuleCat.{u} ↥S₀} {M₁ : ModuleCat.{u} ↥S₁}
  {f : S₁ ⟶ S₀}
  {α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀}
  {e₁ : FramedSquareZeroExtension S₁ M₁}
  {e₀ : FramedSquareZeroExtension S₀ M₀}

/-- Taking the first coordinate of a paired universal factor gives the original algebra value. -/
theorem basePullbackFactorRelative_fst_apply (r : BaseHom f α e₁ e₀) (x : ↥e₁.E) :
    ((e₀.basePullbackFactorRelative f α r).hom.hom x).val.1 = r.hom.hom x :=
  congrArg Prod.fst (e₀.basePullbackFactorRelative_val f α r x)

/-- The first coordinate of the pulled-back framing is the original target framing. -/
theorem basePullback_framingInclusion_fst
    (m : ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) :
    ((e₀.basePullback f).framingInclusion m).val.1 =
      e₀.framingInclusion (show M₀.carrier from m) :=
  congrArg Prod.fst (basePullback_framingInclusion_val e₀ f m)

/-- Derivation translation retains the literal original algebra image and adds its target kernel value. -/
@[simp]
theorem derivation_vadd_apply
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (r : BaseHom f α e₁ e₀) (x : ↥e₁.E) :
    (d +ᵥ r).hom.hom x = r.hom.hom x +
      e₀.framingInclusion (show M₀.carrier from d (e₁.proj.hom x)) := by
  have h := congrArg (fun y : ↥(e₀.basePullback f).E => y.val.1)
    (RelativeHom.derivation_vadd_apply d (e₀.basePullbackFactorRelative f α r) x)
  change (d +ᵥ r).hom.hom x =
    ((e₀.basePullbackFactorRelative f α r).hom.hom x).val.1 +
      ((e₀.basePullback f).framingInclusion (d (e₁.proj.hom x))).val.1 at h
  exact h.trans (congrArg₂ (fun a b : ↥e₀.E => a + b)
    (basePullbackFactorRelative_fst_apply r x)
    (basePullback_framingInclusion_fst (f := f) (e₀ := e₀) (d (e₁.proj.hom x))))

/-- Translation preserves the specified base map on every element. -/
theorem derivation_vadd_proj
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (r : BaseHom f α e₁ e₀) (x : ↥e₁.E) :
    e₀.proj.hom ((d +ᵥ r).hom.hom x) = f.hom (e₁.proj.hom x) :=
  (d +ᵥ r).map_proj x

/-- Translation fixes the actual restricted coefficient map on all framed source kernels. -/
theorem derivation_vadd_frame
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (r : BaseHom f α e₁ e₀) (x : ↥e₁.ker)
    (hx : (d +ᵥ r).hom x.val ∈ e₀.ker) :
    e₀.kerIso ⟨(d +ᵥ r).hom x.val, hx⟩ = α (e₁.kerIso x) :=
  (d +ᵥ r).frame x hx

/-- The literal images of any two maps over the same base map differ in the target kernel. -/
theorem image_difference_mem (r s : BaseHom f α e₁ e₀) (x : ↥e₁.E) :
    r.hom.hom x - s.hom.hom x ∈ e₀.ker := by
  rw [e₀.ker_eq, RingHom.mem_ker]
  change e₀.proj.hom (r.hom.hom x - s.hom.hom x) = 0
  rw [map_sub, r.map_proj, s.map_proj, sub_self]

/-- Including the vector difference gives the actual difference of extending-algebra images. -/
theorem framingInclusion_derivation_vsub (r s : BaseHom f α e₁ e₀) (x : ↥e₁.E) :
    e₀.framingInclusion (show M₀.carrier from
      (r -ᵥ s : Derivation k ↥S₁
        ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) (e₁.proj.hom x)) =
      r.hom.hom x - s.hom.hom x := by
  have h := congrArg (fun y : ↥(e₀.basePullback f).E => y.val.1)
    (RelativeHom.framingInclusion_derivation_vsub
      (e₀.basePullbackFactorRelative f α r) (e₀.basePullbackFactorRelative f α s) x)
  change ((e₀.basePullback f).framingInclusion
    ((r -ᵥ s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) (e₁.proj.hom x))).val.1 =
    ((e₀.basePullbackFactorRelative f α r).hom.hom x).val.1 -
      ((e₀.basePullbackFactorRelative f α s).hom.hom x).val.1 at h
  exact (basePullback_framingInclusion_fst (f := f) (e₀ := e₀) _).symm.trans
    (h.trans (congrArg₂ (fun a b : ↥e₀.E => a - b)
      (basePullbackFactorRelative_fst_apply r x)
      (basePullbackFactorRelative_fst_apply s x)))

/-- Applying the vector difference to a source projection gives the target framing of the image difference. -/
@[simp]
theorem derivation_vsub_apply_proj (r s : BaseHom f α e₁ e₀) (x : ↥e₁.E) :
    (r -ᵥ s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) (e₁.proj.hom x) =
      (show ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier from
        e₀.kerIso ⟨r.hom.hom x - s.hom.hom x, image_difference_mem r s x⟩) := by
  change (show M₀.carrier from
    (r -ᵥ s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) (e₁.proj.hom x)) = _
  apply e₀.framingInclusion_injective
  have hf : e₀.framingInclusion
      (e₀.kerIso ⟨r.hom.hom x - s.hom.hom x, image_difference_mem r s x⟩) =
        r.hom.hom x - s.hom.hom x := by
    change (e₀.kerIso.symm
      (e₀.kerIso ⟨r.hom.hom x - s.hom.hom x, image_difference_mem r s x⟩)).val = _
    exact congrArg Subtype.val (e₀.kerIso.symm_apply_apply _)
  exact (framingInclusion_derivation_vsub r s x).trans hf.symm

/-- Any genuine lift of a source-base element computes the same vector difference. -/
theorem derivation_vsub_apply_lift (r s : BaseHom f α e₁ e₀)
    (a : ↥S₁) (x : ↥e₁.E) (hx : e₁.proj.hom x = a) :
    (r -ᵥ s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) a =
      (show ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier from
        e₀.kerIso ⟨r.hom.hom x - s.hom.hom x, image_difference_mem r s x⟩) := by
  rw [← hx]
  exact derivation_vsub_apply_proj r s x

/-- Native ground-ring linearity of a base-relative map transports each source framing coordinate. -/
theorem map_framingInclusion (r : BaseHom f α e₁ e₀) (m : M₁.carrier) :
    r.hom.hom (e₁.framingInclusion m) =
      e₀.framingInclusion (show M₀.carrier from α m) :=
  r.map_kerIso_symm m

/-- A base-relative reference has zero vector difference from itself. -/
@[simp]
theorem derivation_vsub_self (r : BaseHom f α e₁ e₀) :
    (r -ᵥ r : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) = 0 :=
  RelativeHom.derivation_vsub_self (e₀.basePullbackFactorRelative f α r)

/-- Equal actual algebra maps are exactly the zero vector difference. -/
theorem derivation_vsub_eq_zero_iff (r s : BaseHom f α e₁ e₀) :
    (r -ᵥ s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) = 0 ↔ r = s := by
  constructor
  · intro h
    have hr := derivation_vsub_vadd r s
    rw [h, zero_vadd] at hr
    exact hr.symm
  · rintro rfl
    exact derivation_vsub_self r

end CommAlgCat.FramedSquareZeroExtension.BaseHom
