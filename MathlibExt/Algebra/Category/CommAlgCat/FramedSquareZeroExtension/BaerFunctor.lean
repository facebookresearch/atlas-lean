/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PushoutBaer
public import Mathlib.CategoryTheory.Products.Basic

/-!
# The actual Baer bifunctor of framed extensions

The existing relative Baer map is the quotient of the product algebra map on
the actual common-projection fiber. Its representative formula proves identity
and composition laws for arbitrary common coefficient maps.

At the identity coefficient map this gives the native bifunctor on actual
framed extension maps. Its morphisms retain both original algebra maps; the
construction makes no assertion that maps between different extensions are
unique.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N P : ModuleCat.{u} ↥S}

/-- The actual Baer quotient map on its original fiber representatives. -/
def baerQuotientMk (e₁ e₂ : FramedSquareZeroExtension S M) :
    e₁.baerFiber e₂ →ₐ[k] ↥(e₁.baerSumRep e₂).E :=
  Ideal.Quotient.mkₐ k (e₁.baerIdeal e₂)

/-- Every extending element of the actual Baer representative has a fiber lift. -/
theorem baerQuotientMk_surjective (e₁ e₂ : FramedSquareZeroExtension S M) :
    Function.Surjective (baerQuotientMk e₁ e₂) :=
  Ideal.Quotient.mkₐ_surjective k (e₁.baerIdeal e₂)

/-- The actual common projection is retained by the Baer quotient map. -/
@[simp]
theorem baerQuotientMk_proj (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : e₁.baerFiber e₂) :
    (e₁.baerSumRep e₂).proj.hom (baerQuotientMk e₁ e₂ x) = e₁.baerFiberProj e₂ x :=
  e₁.baerQuotientProj_mk e₂ x

namespace RelativeHom

variable {φ : M.carrier →ₗ[↥S] N.carrier} {ψ : N.carrier →ₗ[↥S] P.carrier}
  {e₁ e₂ : FramedSquareZeroExtension S M}
  {f₁ f₂ : FramedSquareZeroExtension S N}
  {g₁ g₂ : FramedSquareZeroExtension S P}

/-- The existing fiber map retains both original algebra-map values. -/
@[simp]
theorem baerFiberMap_val (h₁ : RelativeHom φ e₁ f₁) (h₂ : RelativeHom φ e₂ f₂)
    (x : e₁.baerFiber e₂) :
    (baerFiberMap h₁ h₂ x).val = (h₁.hom.hom x.val.1, h₂.hom.hom x.val.2) := rfl

/-- The existing relative Baer map has the literal quotient representative formula. -/
@[simp]
theorem baerSumRep_apply_mk (h₁ : RelativeHom φ e₁ f₁) (h₂ : RelativeHom φ e₂ f₂)
    (x : e₁.baerFiber e₂) :
    (h₁.baerSumRep h₂).hom.hom (baerQuotientMk e₁ e₂ x) =
      baerQuotientMk f₁ f₂ (baerFiberMap h₁ h₂ x) := by
  rw [baerSumRep_hom]
  exact baerSumMap_mk h₁ h₂ x

/-- A relative map on a Baer representative is determined by its actual fiber values. -/
theorem baerSumRep_hom_ext {φ₀ : M.carrier →ₗ[↥S] N.carrier}
    {f : FramedSquareZeroExtension S N}
    {h i : RelativeHom φ₀ (e₁.baerSumRep e₂) f}
    (hxi : ∀ x : e₁.baerFiber e₂,
      h.hom.hom (baerQuotientMk e₁ e₂ x) = i.hom.hom (baerQuotientMk e₁ e₂ x)) : h = i := by
  apply RelativeHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro y
  obtain ⟨x, rfl⟩ := baerQuotientMk_surjective e₁ e₂ y
  exact hxi x

/-- The Baer map of the two actual identity relative maps is the identity. -/
@[simp]
theorem baerSumRep_id (e₁ e₂ : FramedSquareZeroExtension S M) :
    (RelativeHom.id e₁).baerSumRep (RelativeHom.id e₂) =
      RelativeHom.id (e₁.baerSumRep e₂) := by
  apply baerSumRep_hom_ext
  intro x
  change ((RelativeHom.id e₁).baerSumRep (RelativeHom.id e₂)).hom.hom
    (baerQuotientMk e₁ e₂ x) = baerQuotientMk e₁ e₂ x
  have hx : baerFiberMap (RelativeHom.id e₁) (RelativeHom.id e₂) x = x :=
    Subtype.ext rfl
  simpa only [baerSumRep_apply_mk] using congrArg (baerQuotientMk e₁ e₂) hx

/-- Actual relative Baer maps compose with the actual common coefficient maps. -/
theorem baerSumRep_comp (h₁ : RelativeHom φ e₁ f₁) (h₂ : RelativeHom φ e₂ f₂)
    (i₁ : RelativeHom ψ f₁ g₁) (i₂ : RelativeHom ψ f₂ g₂) :
    (h₁.comp i₁).baerSumRep (h₂.comp i₂) =
      (h₁.baerSumRep h₂).comp (i₁.baerSumRep i₂) := by
  apply baerSumRep_hom_ext
  intro x
  change ((h₁.comp i₁).baerSumRep (h₂.comp i₂)).hom.hom (baerQuotientMk e₁ e₂ x) =
    (i₁.baerSumRep i₂).hom.hom ((h₁.baerSumRep h₂).hom.hom (baerQuotientMk e₁ e₂ x))
  have hx : baerFiberMap (h₁.comp i₁) (h₂.comp i₂) x =
      baerFiberMap i₁ i₂ (baerFiberMap h₁ h₂ x) := Subtype.ext rfl
  simpa only [baerSumRep_apply_mk] using congrArg (baerQuotientMk g₁ g₂) hx

end RelativeHom

namespace Hom

variable {e₁ e₂ f₁ f₂ g₁ g₂ : FramedSquareZeroExtension S M}

/-- The identity-coefficient relative Baer map is an actual framed map. -/
def baerSumMap (h₁ : e₁ ⟶ f₁) (h₂ : e₂ ⟶ f₂) :
    e₁.baerSumRep e₂ ⟶ f₁.baerSumRep f₂ :=
  ((RelativeHom.ofHom h₁).baerSumRep (RelativeHom.ofHom h₂)).toHom

/-- The actual framed Baer map retains the old relative quotient map. -/
theorem baerSumMap_hom (h₁ : e₁ ⟶ f₁) (h₂ : e₂ ⟶ f₂) :
    (baerSumMap h₁ h₂).hom =
      ((RelativeHom.ofHom h₁).baerSumRep (RelativeHom.ofHom h₂)).hom := rfl

/-- The actual framed Baer map retains its literal fiber representative formula. -/
@[simp]
theorem baerSumMap_apply_mk (h₁ : e₁ ⟶ f₁) (h₂ : e₂ ⟶ f₂) (x : e₁.baerFiber e₂) :
    (baerSumMap h₁ h₂).hom.hom (baerQuotientMk e₁ e₂ x) =
      baerQuotientMk f₁ f₂
        (RelativeHom.baerFiberMap (RelativeHom.ofHom h₁) (RelativeHom.ofHom h₂) x) :=
  RelativeHom.baerSumRep_apply_mk (RelativeHom.ofHom h₁) (RelativeHom.ofHom h₂) x

/-- A framed map on a Baer representative is determined by its actual fiber values. -/
theorem baerSumMap_ext {f : FramedSquareZeroExtension S M}
    {h i : e₁.baerSumRep e₂ ⟶ f}
    (hxi : ∀ x : e₁.baerFiber e₂,
      h.hom.hom (baerQuotientMk e₁ e₂ x) = i.hom.hom (baerQuotientMk e₁ e₂ x)) : h = i := by
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro y
  obtain ⟨x, rfl⟩ := baerQuotientMk_surjective e₁ e₂ y
  exact hxi x

/-- The actual framed Baer map preserves the two identity maps. -/
@[simp]
theorem baerSumMap_id (e₁ e₂ : FramedSquareZeroExtension S M) :
    baerSumMap (𝟙 e₁) (𝟙 e₂) = 𝟙 (e₁.baerSumRep e₂) := by
  apply baerSumMap_ext
  intro x
  change ((RelativeHom.id e₁).baerSumRep (RelativeHom.id e₂)).hom.hom
      (baerQuotientMk e₁ e₂ x) = baerQuotientMk e₁ e₂ x
  exact congrArg (fun h : RelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier)
    (e₁.baerSumRep e₂) (e₁.baerSumRep e₂) => h.hom.hom (baerQuotientMk e₁ e₂ x))
    (RelativeHom.baerSumRep_id e₁ e₂)

/-- The actual framed Baer map preserves categorical composition in both variables. -/
theorem baerSumMap_comp (h₁ : e₁ ⟶ f₁) (h₂ : e₂ ⟶ f₂)
    (i₁ : f₁ ⟶ g₁) (i₂ : f₂ ⟶ g₂) :
    baerSumMap (h₁ ≫ i₁) (h₂ ≫ i₂) = baerSumMap h₁ h₂ ≫ baerSumMap i₁ i₂ := by
  apply baerSumMap_ext
  intro x
  change (((RelativeHom.ofHom h₁).comp (RelativeHom.ofHom i₁)).baerSumRep
      ((RelativeHom.ofHom h₂).comp (RelativeHom.ofHom i₂))).hom.hom
      (baerQuotientMk e₁ e₂ x) =
    (((RelativeHom.ofHom h₁).baerSumRep (RelativeHom.ofHom h₂)).comp
      ((RelativeHom.ofHom i₁).baerSumRep (RelativeHom.ofHom i₂))).hom.hom
      (baerQuotientMk e₁ e₂ x)
  rw [RelativeHom.baerSumRep_comp]

end Hom

/-- The actual Baer representative and its algebra maps form a native bifunctor. -/
def baerSumFunctor :
    FramedSquareZeroExtension S M × FramedSquareZeroExtension S M ⥤
      FramedSquareZeroExtension S M where
  obj e := e.1.baerSumRep e.2
  map h := Hom.baerSumMap h.1 h.2
  map_id e := Hom.baerSumMap_id e.1 e.2
  map_comp h i := Hom.baerSumMap_comp h.1 h.2 i.1 i.2

/-- The native Baer bifunctor retains the actual chosen representative. -/
@[simp]
theorem baerSumFunctor_obj (e₁ e₂ : FramedSquareZeroExtension S M) :
    (baerSumFunctor (S := S) (M := M)).obj (e₁, e₂) = e₁.baerSumRep e₂ := rfl

/-- The native Baer bifunctor retains both actual algebra-map inputs. -/
@[simp]
theorem baerSumFunctor_map {e₁ e₂ f₁ f₂ : FramedSquareZeroExtension S M}
    (h₁ : e₁ ⟶ f₁) (h₂ : e₂ ⟶ f₂) :
    (baerSumFunctor (S := S) (M := M)).map (CategoryTheory.Prod.mkHom h₁ h₂) =
      Hom.baerSumMap h₁ h₂ := rfl

end CommAlgCat.FramedSquareZeroExtension
