/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.BaseHomAffineComposition

/-!
# Source-base pullback of actual base-relative map torsors

The canonical map from a source base pullback to its original extension
precomposes an actual base-relative map. The resulting base map is the genuine
composite, and its coefficient index uses the native restriction-composition
comparison. Derivation coordinates precompose by the new base map. Iteration
commutes with the already constructed pullback comparison on extending algebras.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.BaseHom

variable {k : Type v} [CommRing k] {S₀ S₁ S₂ S₃ : CommAlgCat.{u} k}
  {M₀ : ModuleCat.{u} ↥S₀} {M₁ : ModuleCat.{u} ↥S₁}
  {f : S₁ ⟶ S₀}
  {α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀}
  {e₀ : FramedSquareZeroExtension S₀ M₀}
  {e₁ : FramedSquareZeroExtension S₁ M₁}

/-- Canonical source-base pullback is actual precomposition by the first-coordinate base map. -/
def sourceBasePullback (g : S₂ ⟶ S₁) (r : BaseHom f α e₁ e₀) :
    BaseHom (g ≫ f)
      (compCoefficient g f (𝟙 ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁)) α)
      (e₁.basePullback g) e₀ :=
  (e₁.basePullbackToOriginal g).comp r

/-- It retains the original algebra image of the first coordinate. -/
@[simp]
theorem sourceBasePullback_apply (g : S₂ ⟶ S₁) (r : BaseHom f α e₁ e₀)
    (x : ↥(e₁.basePullback g).E) :
    (sourceBasePullback g r).hom.hom x = r.hom.hom x.val.1 := rfl

/-- Its base projection is the actual composite algebra map. -/
theorem sourceBasePullback_proj (g : S₂ ⟶ S₁) (r : BaseHom f α e₁ e₀)
    (x : ↥(e₁.basePullback g).E) :
    e₀.proj.hom ((sourceBasePullback g r).hom.hom x) =
      (g ≫ f).hom ((e₁.basePullback g).proj.hom x) :=
  (sourceBasePullback g r).map_proj x

/-- The restricted coefficient map uses the same native composite comparison as arbitrary maps. -/
theorem sourceBasePullback_coefficient_apply (g : S₂ ⟶ S₁)
    (m : ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁).carrier) :
    compCoefficient g f (𝟙 ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁)) α m =
      (show ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier from
        α (show M₁.carrier from m)) := rfl

/-- Actual source-base pullback carries a translation by native algebra-map precomposition. -/
theorem sourceBasePullback_derivation_vadd (g : S₂ ⟶ S₁)
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (r : BaseHom f α e₁ e₀) :
    sourceBasePullback g (d +ᵥ r) = precompDerivation g f d +ᵥ sourceBasePullback g r :=
  comp_derivation_vadd d (e₁.basePullbackToOriginal g) r

/-- The same native algebra-map precomposition carries vector differences. -/
theorem sourceBasePullback_derivation_vsub (g : S₂ ⟶ S₁)
    (r s : BaseHom f α e₁ e₀) :
    (sourceBasePullback g r -ᵥ sourceBasePullback g s : Derivation k ↥S₂
      ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier) =
        precompDerivation g f (r -ᵥ s) :=
  derivation_vsub_comp_left (e₁.basePullbackToOriginal g) r s

/-- Reference coordinates are natural for the actual source-base pullback. -/
theorem derivationEquivOf_sourceBasePullback (g : S₂ ⟶ S₁)
    (r₀ r : BaseHom f α e₁ e₀) :
    derivationEquivOf (sourceBasePullback g r₀) (sourceBasePullback g r) =
      precompDerivation g f (derivationEquivOf r₀ r) :=
  sourceBasePullback_derivation_vsub g r r₀

/-- A genuine source-base point evaluates the transported vector at its new projection. -/
theorem sourceBasePullback_derivation_vsub_apply (g : S₂ ⟶ S₁)
    (r s : BaseHom f α e₁ e₀) (x : ↥(e₁.basePullback g).E) :
    (sourceBasePullback g r -ᵥ sourceBasePullback g s : Derivation k ↥S₂
      ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier)
        ((e₁.basePullback g).proj.hom x) =
      (show ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier from
        (r -ᵥ s : Derivation k ↥S₁
          ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
            (g.hom ((e₁.basePullback g).proj.hom x))) := by
  rw [sourceBasePullback_derivation_vsub]
  rfl

/-- Actual source-base pullback preserves existence of a map, with its new coefficient index explicit. -/
theorem sourceBasePullback_nonempty (g : S₂ ⟶ S₁) [Nonempty (BaseHom f α e₁ e₀)] :
    Nonempty (BaseHom (g ≫ f)
      (compCoefficient g f (𝟙 ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁)) α)
      (e₁.basePullback g) e₀) :=
  ⟨sourceBasePullback g (Classical.choice inferInstance)⟩

/-- Two source-base pullbacks commute with the actual flattening comparison on extending algebras. -/
theorem sourceBasePullback_comp_hom (g : S₂ ⟶ S₁) (h : S₃ ⟶ S₂)
    (r : BaseHom f α e₁ e₀) :
    (basePullbackCompositionHom e₁ g h).hom ≫ (sourceBasePullback (h ≫ g) r).hom =
      (sourceBasePullback h (sourceBasePullback g r)).hom := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rfl

/-- Successive native vector transports and direct transport have identical actual target coefficients. -/
theorem precompDerivation_comp_values (g : S₂ ⟶ S₁) (h : S₃ ⟶ S₂)
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (s : ↥S₃) :
    (show M₀.carrier from precompDerivation h (g ≫ f) (precompDerivation g f d) s) =
      (show M₀.carrier from precompDerivation (h ≫ g) f d s) := rfl

section Affine

variable [Nonempty (BaseHom f α e₁ e₀)]

/-- Source-base pullback is affine over the independent ground ring. -/
def sourceBasePullbackAffineMap (g : S₂ ⟶ S₁) :
    letI : Nonempty (BaseHom (g ≫ f)
      (compCoefficient g f (𝟙 ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁)) α)
      (e₁.basePullback g) e₀) := sourceBasePullback_nonempty g
    BaseHom f α e₁ e₀ →ᵃ[k]
      BaseHom (g ≫ f)
        (compCoefficient g f (𝟙 ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁)) α)
        (e₁.basePullback g) e₀ :=
  precompAffineMap (e₁.basePullbackToOriginal g)

/-- The affine source-base transport retains the actual canonical composite. -/
@[simp]
theorem sourceBasePullbackAffineMap_apply (g : S₂ ⟶ S₁) (r : BaseHom f α e₁ e₀) :
    (sourceBasePullbackAffineMap g).toFun r = sourceBasePullback g r := rfl

/-- The linear part is the same native base-precomposition map as on vector differences. -/
@[simp]
theorem sourceBasePullbackAffineMap_linear (g : S₂ ⟶ S₁) :
    (sourceBasePullbackAffineMap g).linear = precompDerivation g f := rfl

end Affine

end CommAlgCat.FramedSquareZeroExtension.BaseHom
