/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.BaseHomDerivationEvaluation
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.BaseHomDerivationTransport

/-!
# Composition of actual base-relative derivation coordinates

For two composable extension maps, changing the first map transports its vector
by the second coefficient map. Changing the second map precomposes its derivation
by the first base map. The native comparison from iterated to direct coefficient
restriction puts these two contributions in the same derivation module.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.BaseHom

variable {k : Type v} [CommRing k] {S₀ S₁ S₂ : CommAlgCat.{u} k}
  {M₀ : ModuleCat.{u} ↥S₀} {M₁ : ModuleCat.{u} ↥S₁} {M₂ : ModuleCat.{u} ↥S₂}
  {f : S₁ ⟶ S₀} {g : S₂ ⟶ S₁}
  {α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀}
  {β : M₂ ⟶ (ModuleCat.restrictScalars g.hom.toRingHom).obj M₁}
  {e₀ : FramedSquareZeroExtension S₀ M₀}
  {e₁ : FramedSquareZeroExtension S₁ M₁} {e₂ : FramedSquareZeroExtension S₂ M₂}

/-- Translating both actual factors gives the sum of native coefficient transport
and native base precomposition of their derivations. -/
theorem derivation_vadd_comp_derivation_vadd
    (d₁ : Derivation k ↥S₂ ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁).carrier)
    (d₀ : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (q : BaseHom g β e₂ e₁) (r : BaseHom f α e₁ e₀) :
    (d₁ +ᵥ q).comp (d₀ +ᵥ r) =
      (postcompDerivation g f α d₁ + precompDerivation g f d₀) +ᵥ q.comp r := by
  apply BaseHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (d₀ +ᵥ r).hom.hom ((d₁ +ᵥ q).hom.hom x) =
    ((postcompDerivation g f α d₁ + precompDerivation g f d₀) +ᵥ q.comp r).hom.hom x
  rw [derivation_vadd_apply d₀ r, (d₁ +ᵥ q).map_proj,
    derivation_vadd_apply d₁ q,
    derivation_vadd_apply (postcompDerivation g f α d₁ + precompDerivation g f d₀) (q.comp r),
    map_add, map_framingInclusion]
  change (r.hom.hom (q.hom.hom x) +
    e₀.framingInclusion (show M₀.carrier from α
      (show M₁.carrier from d₁ (e₂.proj.hom x)))) +
    e₀.framingInclusion (show M₀.carrier from d₀ (g.hom (e₂.proj.hom x))) =
      r.hom.hom (q.hom.hom x) + e₀.framingInclusion
        ((show M₀.carrier from α (show M₁.carrier from d₁ (e₂.proj.hom x))) +
          (show M₀.carrier from d₀ (g.hom (e₂.proj.hom x))))
  rw [map_add, add_assoc]

/-- Postcomposition transports a first-map translation by the actual second coefficient map. -/
theorem derivation_vadd_comp
    (d : Derivation k ↥S₂ ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁).carrier)
    (q : BaseHom g β e₂ e₁) (r : BaseHom f α e₁ e₀) :
    (d +ᵥ q).comp r = postcompDerivation g f α d +ᵥ q.comp r := by
  simpa only [zero_vadd, map_zero, add_zero] using
    derivation_vadd_comp_derivation_vadd d
      (0 : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) q r

/-- Precomposition transports a second-map translation by the actual first base map. -/
theorem comp_derivation_vadd
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (q : BaseHom g β e₂ e₁) (r : BaseHom f α e₁ e₀) :
    q.comp (d +ᵥ r) = precompDerivation g f d +ᵥ q.comp r := by
  simpa only [zero_vadd, map_zero, zero_add] using
    derivation_vadd_comp_derivation_vadd
      (0 : Derivation k ↥S₂ ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁).carrier) d q r

/-- The actual image differences of two composites obey the mixed-base chain rule. -/
theorem derivation_vsub_comp (q₁ q₂ : BaseHom g β e₂ e₁) (r₁ r₂ : BaseHom f α e₁ e₀) :
    (q₁.comp r₁ -ᵥ q₂.comp r₂ : Derivation k ↥S₂
      ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier) =
        postcompDerivation g f α (q₁ -ᵥ q₂) + precompDerivation g f (r₁ -ᵥ r₂) := by
  have h := derivation_vadd_comp_derivation_vadd
    (q₁ -ᵥ q₂ : Derivation k ↥S₂ ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁).carrier)
    (r₁ -ᵥ r₂ : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    q₂ r₂
  rw [derivation_vsub_vadd, derivation_vsub_vadd] at h
  have ht := congrArg (fun t : BaseHom (g ≫ f) (compCoefficient g f β α) e₂ e₀ =>
    (t -ᵥ q₂.comp r₂ : Derivation k ↥S₂
      ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier)) h
  simpa only [derivation_vadd_vsub] using ht

/-- A common actual postcomposition carries differences by its coefficient map. -/
theorem derivation_vsub_comp_right (q₁ q₂ : BaseHom g β e₂ e₁) (r : BaseHom f α e₁ e₀) :
    (q₁.comp r -ᵥ q₂.comp r : Derivation k ↥S₂
      ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier) =
        postcompDerivation g f α (q₁ -ᵥ q₂) := by
  rw [derivation_vsub_comp, derivation_vsub_self, map_zero, add_zero]

/-- A common actual precomposition carries differences by its base map. -/
theorem derivation_vsub_comp_left (q : BaseHom g β e₂ e₁) (r₁ r₂ : BaseHom f α e₁ e₀) :
    (q.comp r₁ -ᵥ q.comp r₂ : Derivation k ↥S₂
      ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier) =
        precompDerivation g f (r₁ -ᵥ r₂) := by
  rw [derivation_vsub_comp, derivation_vsub_self, map_zero, zero_add]

/-- Coordinates of two composites use both actual references and the same native transports. -/
theorem derivationEquivOf_comp (q₀ q : BaseHom g β e₂ e₁) (r₀ r : BaseHom f α e₁ e₀) :
    derivationEquivOf (q₀.comp r₀) (q.comp r) =
      postcompDerivation g f α (derivationEquivOf q₀ q) +
        precompDerivation g f (derivationEquivOf r₀ r) :=
  derivation_vsub_comp q q₀ r r₀

/-- The source projection computes the two contributions to the mixed-base vector chain rule. -/
theorem derivation_vsub_comp_apply_proj
    (q₁ q₂ : BaseHom g β e₂ e₁) (r₁ r₂ : BaseHom f α e₁ e₀) (x : ↥e₂.E) :
    (q₁.comp r₁ -ᵥ q₂.comp r₂ : Derivation k ↥S₂
      ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier) (e₂.proj.hom x) =
        (show ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier from
          α (show M₁.carrier from
            (q₁ -ᵥ q₂ : Derivation k ↥S₂
              ((ModuleCat.restrictScalars g.hom.toRingHom).obj M₁).carrier) (e₂.proj.hom x))) +
          (show ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀).carrier from
            (r₁ -ᵥ r₂ : Derivation k ↥S₁
              ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
                (g.hom (e₂.proj.hom x))) := by
  rw [derivation_vsub_comp]
  rfl

end CommAlgCat.FramedSquareZeroExtension.BaseHom
