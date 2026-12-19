/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.RelativeHomTorsorComposition
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.HomTorsorNaturality

/-!
# Transport of relative framed-map derivation torsors

A commutative square of actual coefficient linear maps induces an actual
relative map between coefficient pushouts. Its universal factor retains the
original algebra-map square, and its vector differences are transported by
native composition with the target coefficient map.

Arbitrary algebra pullback also transports relative derivation translations
and differences. Its coefficient map is native scalar restriction and its
vector map is the native algebra-precomposition map with exact restricted
coefficients. These statements require no flatness or invertibility.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.RelativeHom

variable {k : Type v} [CommRing k] {S S' : CommAlgCat.{u} k}
  {M N M' N' : ModuleCat.{u} ↥S} {φ : M.carrier →ₗ[↥S] N.carrier}
  {e₁ : FramedSquareZeroExtension S M} {e₂ : FramedSquareZeroExtension S N}

/-- The actual target-pushout composite lies over the other side of a coefficient square. -/
def pushoutAlongInput (r : RelativeHom φ e₁ e₂)
    (α : M.carrier →ₗ[↥S] M'.carrier) (β : N.carrier →ₗ[↥S] N'.carrier)
    (φ' : M'.carrier →ₗ[↥S] N'.carrier) (hSquare : β.comp φ = φ'.comp α) :
    RelativeHom (φ'.comp α) e₁ (e₂.pushout β) where
  hom := r.hom ≫ (e₂.pushoutRelativeHom β).hom
  comm := by rw [Category.assoc, (e₂.pushoutRelativeHom β).comm, r.comm]
  frame x hx := by
    have h := (r.comp (e₂.pushoutRelativeHom β)).frame x hx
    change (e₂.pushout β).kerIso ⟨_, hx⟩ = β (φ (e₁.kerIso x)) at h
    change (e₂.pushout β).kerIso ⟨_, hx⟩ = φ' (α (e₁.kerIso x))
    rw [← LinearMap.comp_apply, hSquare, LinearMap.comp_apply] at h
    exact h

/-- A genuine coefficient square induces an actual relative map between its two pushouts. -/
def pushoutAlong (r : RelativeHom φ e₁ e₂)
    (α : M.carrier →ₗ[↥S] M'.carrier) (β : N.carrier →ₗ[↥S] N'.carrier)
    (φ' : M'.carrier →ₗ[↥S] N'.carrier) (hSquare : β.comp φ = φ'.comp α) :
    RelativeHom φ' (e₁.pushout α) (e₂.pushout β) :=
  e₁.pushoutDescRelative α φ' (r.pushoutAlongInput α β φ' hSquare)

/-- The transported relative map retains the actual original algebra-map square. -/
theorem pushoutAlong_comp_hom (r : RelativeHom φ e₁ e₂)
    (α : M.carrier →ₗ[↥S] M'.carrier) (β : N.carrier →ₗ[↥S] N'.carrier)
    (φ' : M'.carrier →ₗ[↥S] N'.carrier) (hSquare : β.comp φ = φ'.comp α) :
    (e₁.pushoutRelativeHom α).hom ≫ (r.pushoutAlong α β φ' hSquare).hom =
      r.hom ≫ (e₂.pushoutRelativeHom β).hom :=
  e₁.pushoutDescRelative_comp_hom α φ' (r.pushoutAlongInput α β φ' hSquare)

/-- The actual original source generator is mapped through the given relative algebra map. -/
@[simp]
theorem pushoutAlong_inl (r : RelativeHom φ e₁ e₂)
    (α : M.carrier →ₗ[↥S] M'.carrier) (β : N.carrier →ₗ[↥S] N'.carrier)
    (φ' : M'.carrier →ₗ[↥S] N'.carrier) (hSquare : β.comp φ = φ'.comp α)
    (x : ↥e₁.E) :
    (r.pushoutAlong α β φ' hSquare).hom.hom ((e₁.pushoutRelativeHom α).hom.hom x) =
      (e₂.pushoutRelativeHom β).hom.hom (r.hom.hom x) :=
  congrArg (fun q : e₁.E ⟶ (e₂.pushout β).E => q.hom x)
    (r.pushoutAlong_comp_hom α β φ' hSquare)

/-- The new coefficient inclusion is mapped by the actual top coefficient map of the square. -/
@[simp]
theorem pushoutAlong_framingInclusion (r : RelativeHom φ e₁ e₂)
    (α : M.carrier →ₗ[↥S] M'.carrier) (β : N.carrier →ₗ[↥S] N'.carrier)
    (φ' : M'.carrier →ₗ[↥S] N'.carrier) (hSquare : β.comp φ = φ'.comp α) (m : M'.carrier) :
    (r.pushoutAlong α β φ' hSquare).hom.hom ((e₁.pushout α).framingInclusion m) =
      (e₂.pushout β).framingInclusion (φ' m) :=
  (r.pushoutAlong α β φ' hSquare).map_framingInclusion m

/-- Coefficient-square pushout transports actual derivation translations by the target map. -/
@[simp]
theorem derivation_vadd_pushoutAlong (r : RelativeHom φ e₁ e₂)
    (α : M.carrier →ₗ[↥S] M'.carrier) (β : N.carrier →ₗ[↥S] N'.carrier)
    (φ' : M'.carrier →ₗ[↥S] N'.carrier) (hSquare : β.comp φ = φ'.comp α)
    (d : Derivation k ↥S N.carrier) :
    (d +ᵥ r).pushoutAlong α β φ' hSquare =
      β.compDer d +ᵥ r.pushoutAlong α β φ' hSquare := by
  apply pushoutRelativeHom_ext e₁ α φ'
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change ((d +ᵥ r).pushoutAlong α β φ' hSquare).hom.hom
      ((e₁.pushoutRelativeHom α).hom.hom x) =
    (β.compDer d +ᵥ r.pushoutAlong α β φ' hSquare).hom.hom
      ((e₁.pushoutRelativeHom α).hom.hom x)
  rw [pushoutAlong_inl, derivation_vadd_apply, derivation_vadd_apply,
    pushoutAlong_inl, (e₁.pushoutRelativeHom α).map_proj, map_add,
    map_framingInclusion]

/-- Coefficient-square pushout transports actual relative vector differences. -/
@[simp]
theorem derivation_vsub_pushoutAlong (f g : RelativeHom φ e₁ e₂)
    (α : M.carrier →ₗ[↥S] M'.carrier) (β : N.carrier →ₗ[↥S] N'.carrier)
    (φ' : M'.carrier →ₗ[↥S] N'.carrier) (hSquare : β.comp φ = φ'.comp α) :
    f.pushoutAlong α β φ' hSquare -ᵥ g.pushoutAlong α β φ' hSquare =
      β.compDer (f -ᵥ g : Derivation k ↥S N.carrier) := by
  have h := congrArg (fun r : RelativeHom φ e₁ e₂ => r.pushoutAlong α β φ' hSquare)
    (derivation_vsub_vadd f g)
  rw [derivation_vadd_pushoutAlong] at h
  have hv := congrArg (fun r : RelativeHom φ' (e₁.pushout α) (e₂.pushout β) =>
    (r -ᵥ g.pushoutAlong α β φ' hSquare : Derivation k ↥S N'.carrier)) h
  rw [derivation_vadd_vsub] at hv
  exact hv.symm

/-- Reference coordinates commute with a genuine coefficient-square pushout. -/
@[simp]
theorem derivationEquivOf_pushoutAlong (g f : RelativeHom φ e₁ e₂)
    (α : M.carrier →ₗ[↥S] M'.carrier) (β : N.carrier →ₗ[↥S] N'.carrier)
    (φ' : M'.carrier →ₗ[↥S] N'.carrier) (hSquare : β.comp φ = φ'.comp α) :
    derivationEquivOf (g.pushoutAlong α β φ' hSquare) (f.pushoutAlong α β φ' hSquare) =
      β.compDer (derivationEquivOf g f) :=
  derivation_vsub_pushoutAlong f g α β φ' hSquare

/-- Algebra pullback retains relative translations with native restricted coefficients. -/
@[simp]
theorem derivation_vadd_basePullback (a : S' ⟶ S)
    (d : Derivation k ↥S N.carrier) (r : RelativeHom φ e₁ e₂) :
    basePullbackMapRelative a (d +ᵥ r) =
      basePullbackDerivation a d +ᵥ basePullbackMapRelative a r := by
  apply RelativeHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  change ((basePullbackMapRelative a (d +ᵥ r)).hom.hom x).val =
    ((basePullbackDerivation a d +ᵥ basePullbackMapRelative a r).hom.hom x).val
  rw [basePullbackMapRelative_val, derivation_vadd_apply]
  change ((d +ᵥ r).hom.hom x.val.1, x.val.2) =
    (r.hom.hom x.val.1 +
        ((e₂.basePullback a).framingInclusion (basePullbackDerivation a d x.val.2)).val.1,
      x.val.2 + ((e₂.basePullback a).framingInclusion
        (basePullbackDerivation a d x.val.2)).val.2)
  have hx : e₁.proj.hom x.val.1 = a.hom x.val.2 := x.property
  simp only [derivation_vadd_apply, basePullback_framingInclusion_val,
    basePullbackDerivation_apply, hx, add_zero]

/-- Algebra pullback transports actual relative vector differences by native precomposition. -/
@[simp]
theorem derivation_vsub_basePullback (a : S' ⟶ S) (f g : RelativeHom φ e₁ e₂) :
    basePullbackMapRelative a f -ᵥ basePullbackMapRelative a g =
      basePullbackDerivation a (f -ᵥ g : Derivation k ↥S N.carrier) := by
  have h := congrArg (fun r : RelativeHom φ e₁ e₂ => basePullbackMapRelative a r)
    (derivation_vsub_vadd f g)
  rw [derivation_vadd_basePullback] at h
  have hv := congrArg (fun r : RelativeHom
      ((ModuleCat.restrictScalars a.hom.toRingHom).map
        (ModuleCat.ofHom (X := M) (Y := N) φ)).hom (e₁.basePullback a) (e₂.basePullback a) =>
    (r -ᵥ basePullbackMapRelative a g :
      Derivation k ↥S' ((ModuleCat.restrictScalars a.hom.toRingHom).obj N).carrier)) h
  rw [derivation_vadd_vsub] at hv
  exact hv.symm

/-- Reference coordinates commute with arbitrary actual algebra pullback. -/
@[simp]
theorem derivationEquivOf_basePullback (a : S' ⟶ S) (g f : RelativeHom φ e₁ e₂) :
    derivationEquivOf (basePullbackMapRelative a g) (basePullbackMapRelative a f) =
      basePullbackDerivation a (derivationEquivOf g f) :=
  derivation_vsub_basePullback a f g

/-- Coordinate reconstruction retains the actual pulled-back relative map. -/
theorem derivationEquivOf_symm_basePullback (a : S' ⟶ S)
    (g : RelativeHom φ e₁ e₂) (d : Derivation k ↥S N.carrier) :
    basePullbackMapRelative a ((derivationEquivOf g).symm d) =
      (derivationEquivOf (basePullbackMapRelative a g)).symm (basePullbackDerivation a d) :=
  derivation_vadd_basePullback a d g

section AffineTransport

variable [Nonempty (RelativeHom φ e₁ e₂)]

/-- A coefficient square acts by a native affine map on actual nonempty relative-map torsors. -/
def pushoutAlongAffineMap (α : M.carrier →ₗ[↥S] M'.carrier)
    (β : N.carrier →ₗ[↥S] N'.carrier) (φ' : M'.carrier →ₗ[↥S] N'.carrier)
    (hSquare : β.comp φ = φ'.comp α) :
    letI : Nonempty (RelativeHom φ' (e₁.pushout α) (e₂.pushout β)) :=
      Nonempty.map (fun r : RelativeHom φ e₁ e₂ => r.pushoutAlong α β φ' hSquare) inferInstance
    RelativeHom φ e₁ e₂ →ᵃ[↥S] RelativeHom φ' (e₁.pushout α) (e₂.pushout β) := by
  letI : Nonempty (RelativeHom φ' (e₁.pushout α) (e₂.pushout β)) :=
    Nonempty.map (fun r : RelativeHom φ e₁ e₂ => r.pushoutAlong α β φ' hSquare) inferInstance
  exact
    { toFun := fun r => r.pushoutAlong α β φ' hSquare
      linear := β.compDer
      map_vadd' := fun r d => derivation_vadd_pushoutAlong r α β φ' hSquare d }

/-- The native affine coefficient-square map retains the actual universal algebra map. -/
@[simp]
theorem pushoutAlongAffineMap_apply (α : M.carrier →ₗ[↥S] M'.carrier)
    (β : N.carrier →ₗ[↥S] N'.carrier) (φ' : M'.carrier →ₗ[↥S] N'.carrier)
    (hSquare : β.comp φ = φ'.comp α) (r : RelativeHom φ e₁ e₂) :
    (pushoutAlongAffineMap α β φ' hSquare).toFun r = r.pushoutAlong α β φ' hSquare := rfl

/-- Its linear part is the native derivation map of the actual target coefficient map. -/
@[simp]
theorem pushoutAlongAffineMap_linear (α : M.carrier →ₗ[↥S] M'.carrier)
    (β : N.carrier →ₗ[↥S] N'.carrier) (φ' : M'.carrier →ₗ[↥S] N'.carrier)
    (hSquare : β.comp φ = φ'.comp α) :
    (pushoutAlongAffineMap (e₁ := e₁) (e₂ := e₂) α β φ' hSquare).linear = β.compDer := rfl

/-- Arbitrary algebra pullback is a native ground-ring affine map on relative-map torsors. -/
def basePullbackAffineMap (a : S' ⟶ S) :
    letI : Nonempty (RelativeHom
      ((ModuleCat.restrictScalars a.hom.toRingHom).map
        (ModuleCat.ofHom (X := M) (Y := N) φ)).hom (e₁.basePullback a) (e₂.basePullback a)) :=
      Nonempty.map (fun r : RelativeHom φ e₁ e₂ => basePullbackMapRelative a r) inferInstance
    RelativeHom φ e₁ e₂ →ᵃ[k] RelativeHom
      ((ModuleCat.restrictScalars a.hom.toRingHom).map
        (ModuleCat.ofHom (X := M) (Y := N) φ)).hom (e₁.basePullback a) (e₂.basePullback a) := by
  letI : Nonempty (RelativeHom
    ((ModuleCat.restrictScalars a.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)).hom (e₁.basePullback a) (e₂.basePullback a)) :=
    Nonempty.map (fun r : RelativeHom φ e₁ e₂ => basePullbackMapRelative a r) inferInstance
  exact
    { toFun := fun r => basePullbackMapRelative a r
      linear := basePullbackDerivation (M := N) a
      map_vadd' := fun r d => derivation_vadd_basePullback a d r }

/-- The native affine pullback retains the actual compatible-pair map. -/
@[simp]
theorem basePullbackAffineMap_apply (a : S' ⟶ S) (r : RelativeHom φ e₁ e₂) :
    (basePullbackAffineMap a).toFun r = basePullbackMapRelative a r := rfl

/-- Its linear part is native precomposition into the exact restricted target coefficients. -/
@[simp]
theorem basePullbackAffineMap_linear (a : S' ⟶ S) :
    (basePullbackAffineMap (φ := φ) (e₁ := e₁) (e₂ := e₂) a).linear =
      basePullbackDerivation (M := N) a := rfl

end AffineTransport

end CommAlgCat.FramedSquareZeroExtension.RelativeHom
