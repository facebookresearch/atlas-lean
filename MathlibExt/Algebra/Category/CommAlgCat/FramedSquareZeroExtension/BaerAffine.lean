/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerDerivations
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Native affine and group maps of the Baer bifunctor

The actual Baer map on a pair of nonempty framed-map torsors is a native affine
map. Its linear part adds the two native derivation vectors. The same statement
holds for relative maps over an arbitrary common coefficient map.

The native Baer bifunctor also sends actual pairs of isomorphisms to actual
isomorphisms. Its maps on native endomorphism and automorphism groups retain
the sum of the two derivations, with the native reversed multiplication order.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N : ModuleCat.{u} ↥S}

/-- The native residue-algebra linear sum of the two derivation vectors. -/
def baerDerivationSum :
    (Derivation k ↥S N.carrier × Derivation k ↥S N.carrier) →ₗ[↥S]
      Derivation k ↥S N.carrier :=
  LinearMap.fst ↥S _ _ + LinearMap.snd ↥S _ _

/-- The linear sum retains the two literal native derivation values. -/
@[simp]
theorem baerDerivationSum_apply (d₁ d₂ : Derivation k ↥S N.carrier) :
    baerDerivationSum (d₁, d₂) = d₁ + d₂ := rfl

namespace RelativeHom

variable {φ : M.carrier →ₗ[↥S] N.carrier}
  {e₁ e₂ : FramedSquareZeroExtension S M} {f₁ f₂ : FramedSquareZeroExtension S N}
  [Nonempty (RelativeHom φ e₁ f₁)] [Nonempty (RelativeHom φ e₂ f₂)]

/-- The actual relative Baer map is a native affine map with derivation-sum linear part. -/
def baerSumRepAffineMap :
    letI : Nonempty (RelativeHom φ (e₁.baerSumRep e₂) (f₁.baerSumRep f₂)) :=
      Nonempty.map (fun h : RelativeHom φ e₁ f₁ × RelativeHom φ e₂ f₂ => h.1.baerSumRep h.2)
        inferInstance
    (RelativeHom φ e₁ f₁ × RelativeHom φ e₂ f₂) →ᵃ[↥S]
      RelativeHom φ (e₁.baerSumRep e₂) (f₁.baerSumRep f₂) := by
  letI : Nonempty (RelativeHom φ (e₁.baerSumRep e₂) (f₁.baerSumRep f₂)) :=
    Nonempty.map (fun h : RelativeHom φ e₁ f₁ × RelativeHom φ e₂ f₂ => h.1.baerSumRep h.2)
      inferInstance
  exact
    { toFun := fun h => h.1.baerSumRep h.2
      linear := baerDerivationSum
      map_vadd' := fun h d => baerSumRep_derivation_vadd d.1 d.2 h.1 h.2 }

/-- The native affine map retains the actual relative quotient map. -/
@[simp]
theorem baerSumRepAffineMap_apply (h₁ : RelativeHom φ e₁ f₁) (h₂ : RelativeHom φ e₂ f₂) :
    (baerSumRepAffineMap (φ := φ)).toFun (h₁, h₂) = h₁.baerSumRep h₂ := rfl

/-- The actual relative affine map has native derivation-sum linear part. -/
@[simp]
theorem baerSumRepAffineMap_linear :
    (baerSumRepAffineMap (φ := φ) (e₁ := e₁) (e₂ := e₂) (f₁ := f₁) (f₂ := f₂)).linear =
      baerDerivationSum (N := N) := rfl

end RelativeHom

namespace Hom

variable {e₁ e₂ f₁ f₂ : FramedSquareZeroExtension S M}
  [Nonempty (e₁ ⟶ f₁)] [Nonempty (e₂ ⟶ f₂)]

/-- The actual framed Baer map is a native affine map on the product of map torsors. -/
def baerSumAffineMap :
    letI : Nonempty (e₁.baerSumRep e₂ ⟶ f₁.baerSumRep f₂) :=
      Nonempty.map (fun h : (e₁ ⟶ f₁) × (e₂ ⟶ f₂) => baerSumMap h.1 h.2) inferInstance
    ((e₁ ⟶ f₁) × (e₂ ⟶ f₂)) →ᵃ[↥S] (e₁.baerSumRep e₂ ⟶ f₁.baerSumRep f₂) := by
  letI : Nonempty (e₁.baerSumRep e₂ ⟶ f₁.baerSumRep f₂) :=
    Nonempty.map (fun h : (e₁ ⟶ f₁) × (e₂ ⟶ f₂) => baerSumMap h.1 h.2) inferInstance
  exact
    { toFun := fun h => baerSumMap h.1 h.2
      linear := baerDerivationSum
      map_vadd' := fun h d => baerSumMap_derivation_vadd d.1 d.2 h.1 h.2 }

/-- The native affine map retains both actual framed-map inputs. -/
@[simp]
theorem baerSumAffineMap_apply (h₁ : e₁ ⟶ f₁) (h₂ : e₂ ⟶ f₂) :
    baerSumAffineMap.toFun (h₁, h₂) = baerSumMap h₁ h₂ := rfl

/-- The actual framed affine map has native derivation-sum linear part. -/
@[simp]
theorem baerSumAffineMap_linear :
    (baerSumAffineMap (e₁ := e₁) (e₂ := e₂) (f₁ := f₁) (f₂ := f₂)).linear =
      baerDerivationSum (N := M) := rfl

end Hom

/-- The native Baer bifunctor sends two actual framed isomorphisms to their actual Baer isomorphism. -/
def baerSumIso {e₁ e₂ f₁ f₂ : FramedSquareZeroExtension S M}
    (a₁ : e₁ ≅ f₁) (a₂ : e₂ ≅ f₂) : e₁.baerSumRep e₂ ≅ f₁.baerSumRep f₂ :=
  (baerSumFunctor (S := S) (M := M)).mapIso (a₁.prod a₂)

/-- The native Baer isomorphism retains the actual quotient hom map. -/
@[simp]
theorem baerSumIso_hom {e₁ e₂ f₁ f₂ : FramedSquareZeroExtension S M}
    (a₁ : e₁ ≅ f₁) (a₂ : e₂ ≅ f₂) :
    (baerSumIso a₁ a₂).hom = Hom.baerSumMap a₁.hom a₂.hom := rfl

/-- The native Baer isomorphism retains the actual quotient inverse map. -/
@[simp]
theorem baerSumIso_inv {e₁ e₂ f₁ f₂ : FramedSquareZeroExtension S M}
    (a₁ : e₁ ≅ f₁) (a₂ : e₂ ≅ f₂) :
    (baerSumIso a₁ a₂).inv = Hom.baerSumMap a₁.inv a₂.inv := rfl

namespace End

/-- The actual Baer bifunctor as a native homomorphism of endomorphism groups. -/
def baerSumMapMulHom (e₁ e₂ : FramedSquareZeroExtension S M) :
    (CategoryTheory.End e₁ × CategoryTheory.End e₂) →* CategoryTheory.End (e₁.baerSumRep e₂) where
  toFun h := CategoryTheory.End.of (Hom.baerSumMap h.1.asHom h.2.asHom)
  map_one' := by
    apply CategoryTheory.End.ext
    exact Hom.baerSumMap_id e₁ e₂
  map_mul' h i := by
    apply CategoryTheory.End.ext
    change Hom.baerSumMap (i.1.asHom ≫ h.1.asHom) (i.2.asHom ≫ h.2.asHom) =
      Hom.baerSumMap i.1.asHom i.2.asHom ≫ Hom.baerSumMap h.1.asHom h.2.asHom
    exact Hom.baerSumMap_comp i.1.asHom i.2.asHom h.1.asHom h.2.asHom

/-- The native endomorphism map retains both original actual homs. -/
@[simp]
theorem baerSumMapMulHom_asHom (e₁ e₂ : FramedSquareZeroExtension S M)
    (h₁ : CategoryTheory.End e₁) (h₂ : CategoryTheory.End e₂) :
    (baerSumMapMulHom e₁ e₂ (h₁, h₂)).asHom = Hom.baerSumMap h₁.asHom h₂.asHom := rfl

/-- The actual Baer map adds the two native endomorphism derivations. -/
@[simp]
theorem derivationMulEquiv_baerSumMap (e₁ e₂ : FramedSquareZeroExtension S M)
    (h₁ : CategoryTheory.End e₁) (h₂ : CategoryTheory.End e₂) :
    derivationMulEquiv (e₁.baerSumRep e₂) (baerSumMapMulHom e₁ e₂ (h₁, h₂)) =
      derivationMulEquiv e₁ h₁ * derivationMulEquiv e₂ h₂ := by
  rw [derivationMulEquiv_apply, baerSumMapMulHom_asHom, Hom.toDerivation_baerSumMap,
    derivationMulEquiv_apply, derivationMulEquiv_apply]
  exact _root_.ofAdd_add _ _

end End

namespace Aut

/-- The native Baer bifunctor as an actual homomorphism of automorphism groups. -/
def baerSumMapMulHom (e₁ e₂ : FramedSquareZeroExtension S M) :
    (CategoryTheory.Aut e₁ × CategoryTheory.Aut e₂) →* CategoryTheory.Aut (e₁.baerSumRep e₂) where
  toFun a := CategoryTheory.Aut.of (baerSumIso a.1.asIso a.2.asIso)
  map_one' := by
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact Hom.baerSumMap_id e₁ e₂
  map_mul' a b := by
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    change Hom.baerSumMap (b.1.asIso.hom ≫ a.1.asIso.hom) (b.2.asIso.hom ≫ a.2.asIso.hom) =
      Hom.baerSumMap b.1.asIso.hom b.2.asIso.hom ≫ Hom.baerSumMap a.1.asIso.hom a.2.asIso.hom
    exact Hom.baerSumMap_comp b.1.asIso.hom b.2.asIso.hom a.1.asIso.hom a.2.asIso.hom

/-- The native automorphism Baer map retains its actual framed quotient hom. -/
@[simp]
theorem baerSumMapMulHom_hom (e₁ e₂ : FramedSquareZeroExtension S M)
    (a₁ : CategoryTheory.Aut e₁) (a₂ : CategoryTheory.Aut e₂) :
    (baerSumMapMulHom e₁ e₂ (a₁, a₂)).asIso.hom =
      Hom.baerSumMap a₁.asIso.hom a₂.asIso.hom := rfl

/-- Its inverse retains the two actual inverse framed maps. -/
@[simp]
theorem baerSumMapMulHom_inv (e₁ e₂ : FramedSquareZeroExtension S M)
    (a₁ : CategoryTheory.Aut e₁) (a₂ : CategoryTheory.Aut e₂) :
    (baerSumMapMulHom e₁ e₂ (a₁, a₂)).asIso.inv =
      Hom.baerSumMap a₁.asIso.inv a₂.asIso.inv := rfl

/-- The actual Baer map of two native derivation automorphisms is their summed automorphism. -/
@[simp]
theorem baerSumMapMulHom_ofDerivation (e₁ e₂ : FramedSquareZeroExtension S M)
    (d₁ d₂ : Derivation k ↥S M.carrier) :
    baerSumMapMulHom e₁ e₂ (ofDerivation e₁ d₁, ofDerivation e₂ d₂) =
      ofDerivation (e₁.baerSumRep e₂) (d₁ + d₂) := by
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  rw [baerSumMapMulHom_hom, ofDerivation_hom, ofDerivation_hom, ofDerivation_hom]
  exact Hom.baerSumMap_ofDerivation e₁ e₂ d₁ d₂

/-- The native automorphism Baer map retains the sum of the two associated derivations. -/
@[simp]
theorem toDerivation_baerSumMap (e₁ e₂ : FramedSquareZeroExtension S M)
    (a₁ : CategoryTheory.Aut e₁) (a₂ : CategoryTheory.Aut e₂) :
    CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation (baerSumMapMulHom e₁ e₂ (a₁, a₂)) =
      CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a₁ +
        CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a₂ := by
  change Hom.toDerivation (baerSumMapMulHom e₁ e₂ (a₁, a₂)).asIso.hom = _
  rw [baerSumMapMulHom_hom, Hom.toDerivation_baerSumMap]

/-- The actual automorphism Baer map becomes native derivation-group multiplication. -/
@[simp]
theorem derivationMulEquiv_baerSumMap (e₁ e₂ : FramedSquareZeroExtension S M)
    (a₁ : CategoryTheory.Aut e₁) (a₂ : CategoryTheory.Aut e₂) :
    derivationMulEquiv (e₁.baerSumRep e₂) (baerSumMapMulHom e₁ e₂ (a₁, a₂)) =
      derivationMulEquiv e₁ a₁ * derivationMulEquiv e₂ a₂ := by
  rw [derivationMulEquiv_apply, toDerivation_baerSumMap,
    derivationMulEquiv_apply, derivationMulEquiv_apply]
  exact _root_.ofAdd_add _ _

end Aut

end CommAlgCat.FramedSquareZeroExtension
