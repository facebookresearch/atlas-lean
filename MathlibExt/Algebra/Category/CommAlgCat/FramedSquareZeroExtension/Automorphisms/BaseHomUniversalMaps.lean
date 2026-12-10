/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackUniversal
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PushoutUniversal

/-!
# Universal framed factors of maps changing base and coefficients

For a map `f : S₁ → S₀` and a linear coefficient map `α : M₁ → f* M₀`,
an actual `BaseHom f α e₁ e₀` is equivalent to an ordinary framed map
from the coefficient pushout of `e₁` to the base pullback of `e₀`.
Both directions are the existing universal maps, and their extending-algebra
values are retained literally. Existence is consequently equality of the two
actual framed extension classes. No comparison with derived cohomology is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.BaseHom

variable {k : Type v} [CommRing k] {S₀ S₁ : CommAlgCat.{u} k}
  {M₀ : ModuleCat.{u} ↥S₀} {M₁ : ModuleCat.{u} ↥S₁}
  {f : S₁ ⟶ S₀}
  {α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀}
  {e₁ : FramedSquareZeroExtension S₁ M₁}
  {e₀ : FramedSquareZeroExtension S₀ M₀}

/-- Coefficient pushout and base pullback give the universal ordinary framed factor
of a map over arbitrary base and coefficient maps. -/
def universalFramedHomEquiv (f : S₁ ⟶ S₀)
    (α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀)
    (e₁ : FramedSquareZeroExtension S₁ M₁) (e₀ : FramedSquareZeroExtension S₀ M₀) :
    BaseHom f α e₁ e₀ ≃ (e₁.pushout α.hom ⟶ e₀.basePullback f) :=
  (e₀.basePullbackRelativeHomEquiv f α e₁).symm.trans
    (e₁.pushoutHomEquiv α.hom (e₀.basePullback f)).symm

/-- The forward universal factor is the existing pushout descent of the paired lift. -/
@[simp]
theorem universalFramedHomEquiv_apply (r : BaseHom f α e₁ e₀) :
    universalFramedHomEquiv f α e₁ e₀ r =
      e₁.pushoutDesc α.hom (e₀.basePullbackFactorRelative f α r) := rfl

/-- Restricting a framed universal factor and taking its first coordinate recovers the base map. -/
@[simp]
theorem universalFramedHomEquiv_symm_apply
    (h : e₁.pushout α.hom ⟶ e₀.basePullback f) :
    (universalFramedHomEquiv f α e₁ e₀).symm h =
      e₀.basePullbackOriginalMap f α (e₁.pushoutHomEquiv α.hom (e₀.basePullback f) h) := rfl

/-- The universal factor evaluates the canonical pushout image by the actual paired lift. -/
theorem universalFramedHomEquiv_apply_pushout (r : BaseHom f α e₁ e₀) (x : ↥e₁.E) :
    (universalFramedHomEquiv f α e₁ e₀ r).hom.hom
      ((e₁.pushoutRelativeHom α.hom).hom.hom x) =
        (e₀.basePullbackFactorRelative f α r).hom.hom x :=
  congrArg (fun h : e₁.E ⟶ (e₀.basePullback f).E => h.hom x)
    (e₁.pushoutDesc_comp_hom α.hom (e₀.basePullbackFactorRelative f α r))

/-- The algebra and new-base coordinates of the universal factor are the original map and projection. -/
theorem universalFramedHomEquiv_apply_val (r : BaseHom f α e₁ e₀) (x : ↥e₁.E) :
    ((universalFramedHomEquiv f α e₁ e₀ r).hom.hom
      ((e₁.pushoutRelativeHom α.hom).hom.hom x)).val =
        (r.hom.hom x, e₁.proj.hom x) :=
  (congrArg (fun y : ↥(e₀.basePullback f).E => y.val)
    (universalFramedHomEquiv_apply_pushout r x)).trans
      (e₀.basePullbackFactorRelative_val f α r x)

/-- Any ordinary framed map between the two universal extensions yields an actual base-relative map. -/
theorem nonempty_iff_universal_framedHom :
    Nonempty (BaseHom f α e₁ e₀) ↔
      Nonempty (e₁.pushout α.hom ⟶ e₀.basePullback f) :=
  (universalFramedHomEquiv f α e₁ e₀).nonempty_congr

/-- Maps over fixed base and coefficient maps exist exactly when the two actual universal
framed extensions are equivalent. The extending-algebra isomorphism is supplied by the factor. -/
theorem nonempty_iff_equiv_pushout_pullback :
    Nonempty (BaseHom f α e₁ e₀) ↔ (e₁.pushout α.hom).Equiv (e₀.basePullback f) :=
  nonempty_iff_universal_framedHom.trans Hom.nonempty_iff_equiv

/-- The obstruction to existence is equality of the actual coefficient-pushout and
base-pullback classes in the same framed extension quotient. -/
theorem nonempty_iff_class_eq :
    Nonempty (BaseHom f α e₁ e₀) ↔
      (Quotient.mk' (e₁.pushout α.hom) :
        Exalcomm S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀)) =
          Quotient.mk' (e₀.basePullback f) := by
  rw [nonempty_iff_equiv_pushout_pullback]
  exact ⟨Quotient.sound, Quotient.exact⟩

end CommAlgCat.FramedSquareZeroExtension.BaseHom
