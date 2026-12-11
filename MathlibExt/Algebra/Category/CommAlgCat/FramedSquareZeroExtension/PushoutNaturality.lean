/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PushoutUniversal
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Reframing

/-!
# Functoriality of coefficient pushout for framed extensions

The actual universal coefficient maps transport framed algebra morphisms.
Identity and composite coefficient maps give framed isomorphisms between
their pushouts. A coefficient linear equivalence identifies the pushout
with the existing reframing of the original extension.

All comparisons are induced by the quotient's universal maps. The
coefficient modules are arbitrary, and the extending algebra retains
only its original k-algebra structure.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace CommAlgCat.FramedSquareZeroExtension

universe v u

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N P : ModuleCat.{u} ↥S}

/-- Transport a framed map by the actual universal coefficient pushout. -/
def pushoutMap (φ : M.carrier →ₗ[↥S] N.carrier)
    {e f : FramedSquareZeroExtension S M} (h : Hom e f) :
    Hom (e.pushout φ) (f.pushout φ) :=
  pushoutDesc e φ ((RelativeHom.ofHom h).comp (pushoutRelativeHom f φ))

/-- The map back from identity coefficient pushout is the lift of the original identity. -/
def pushoutIdentityHom (e : FramedSquareZeroExtension S M) :
    Hom (e.pushout (LinearMap.id : M.carrier →ₗ[↥S] M.carrier)) e :=
  pushoutDesc e LinearMap.id (RelativeHom.id e)

/-- The reverse identity map is the actual quotient inclusion. -/
def pushoutIdentityInv (e : FramedSquareZeroExtension S M) :
    Hom e (e.pushout (LinearMap.id : M.carrier →ₗ[↥S] M.carrier)) :=
  (pushoutRelativeHom e LinearMap.id).toHom

/-- Two successive universal lifts give the map to the pushout along the composite. -/
def pushoutCompositionMiddle (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier) :
    RelativeHom ψ (e.pushout φ) (e.pushout (ψ.comp φ)) :=
  pushoutDescRelative e φ ψ (pushoutRelativeHom e (ψ.comp φ))

/-- The second universal lift gives the map from the two successive pushouts. -/
def pushoutCompositionHom (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier) :
    Hom ((e.pushout φ).pushout ψ) (e.pushout (ψ.comp φ)) :=
  pushoutDesc (e.pushout φ) ψ
    (pushoutCompositionMiddle e φ ψ)

/-- The reverse comparison lifts the actual two-step inclusion of the original algebra. -/
def pushoutCompositionInv (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier) :
    Hom (e.pushout (ψ.comp φ)) ((e.pushout φ).pushout ψ) :=
  pushoutDesc e (ψ.comp φ)
    ((pushoutRelativeHom e φ).comp (pushoutRelativeHom (e.pushout φ) ψ))

/-- Reframing has its actual identity algebra map over the coefficient linear equivalence. -/
def relativeReframe (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) : RelativeHom α.toLinearMap e (e.reframe α) where
  hom := 𝟙 e.E
  comm := Category.id_comp e.proj
  frame x hx := by
    change α (e.kerIso ⟨x.val, hx⟩) = α (e.kerIso x)
    exact congrArg (fun y => α (e.kerIso y)) (Subtype.ext rfl)

/-- A coefficient equivalence induces its comparison to the existing reframe by universal lift. -/
def pushoutReframeHom (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) : Hom (e.pushout α.toLinearMap) (e.reframe α) :=
  pushoutDesc e α.toLinearMap (relativeReframe e α)

/-- The same actual quotient inclusion is framed after the source coefficient is changed. -/
def pushoutReframeInv (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) : Hom (e.reframe α) (e.pushout α.toLinearMap) where
  hom := (pushoutRelativeHom e α.toLinearMap).hom
  comm := (pushoutRelativeHom e α.toLinearMap).comm
  frame x hx := (pushoutRelativeHom e α.toLinearMap).frame x hx

@[reassoc]
theorem pushoutMap_comp_hom (φ : M.carrier →ₗ[↥S] N.carrier)
    {e f : FramedSquareZeroExtension S M} (h : Hom e f) :
    (pushoutRelativeHom e φ).hom ≫ (pushoutMap φ h).hom =
      h.hom ≫ (pushoutRelativeHom f φ).hom :=
  pushoutDesc_comp_hom e φ ((RelativeHom.ofHom h).comp (pushoutRelativeHom f φ))

theorem pushoutMap_id (φ : M.carrier →ₗ[↥S] N.carrier)
    (e : FramedSquareZeroExtension S M) : pushoutMap φ (Hom.id e) = Hom.id (e.pushout φ) := by
  apply pushoutHom_ext e φ
  rw [pushoutMap_comp_hom]
  change (𝟙 e.E) ≫ (pushoutRelativeHom e φ).hom =
    (pushoutRelativeHom e φ).hom ≫ 𝟙 (e.pushout φ).E
  rw [Category.id_comp, Category.comp_id]

theorem pushoutMap_comp (φ : M.carrier →ₗ[↥S] N.carrier)
    {e f g : FramedSquareZeroExtension S M} (h : Hom e f) (i : Hom f g) :
    pushoutMap φ (h.comp i) = (pushoutMap φ h).comp (pushoutMap φ i) := by
  apply pushoutHom_ext e φ
  change (pushoutRelativeHom e φ).hom ≫ (pushoutMap φ (h.comp i)).hom =
    (pushoutRelativeHom e φ).hom ≫ ((pushoutMap φ h).hom ≫ (pushoutMap φ i).hom)
  calc
    _ = (h.hom ≫ i.hom) ≫ (pushoutRelativeHom g φ).hom := pushoutMap_comp_hom φ (h.comp i)
    _ = h.hom ≫ (i.hom ≫ (pushoutRelativeHom g φ).hom) := Category.assoc _ _ _
    _ = h.hom ≫ ((pushoutRelativeHom f φ).hom ≫ (pushoutMap φ i).hom) :=
      congrArg (fun t => h.hom ≫ t) (pushoutMap_comp_hom φ i).symm
    _ = (h.hom ≫ (pushoutRelativeHom f φ).hom) ≫ (pushoutMap φ i).hom :=
      (Category.assoc _ _ _).symm
    _ = ((pushoutRelativeHom e φ).hom ≫ (pushoutMap φ h).hom) ≫ (pushoutMap φ i).hom :=
      congrArg (fun t => t ≫ (pushoutMap φ i).hom) (pushoutMap_comp_hom φ h).symm
    _ = _ := Category.assoc _ _ _

/-- Coefficient pushout is a functor on the actual category of framed extensions. -/
def pushoutFunctor (φ : M.carrier →ₗ[↥S] N.carrier) :
    FramedSquareZeroExtension S M ⥤ FramedSquareZeroExtension S N where
  obj e := e.pushout φ
  map h := pushoutMap φ h
  map_id e := pushoutMap_id φ e
  map_comp h i := pushoutMap_comp φ h i

@[reassoc]
theorem pushoutIdentityHom_comp_hom (e : FramedSquareZeroExtension S M) :
    (pushoutRelativeHom e LinearMap.id).hom ≫ (pushoutIdentityHom e).hom = 𝟙 e.E :=
  pushoutDesc_comp_hom e LinearMap.id (RelativeHom.id e)

/-- The identity coefficient comparison and the canonical inclusion are inverse framed maps. -/
def pushoutIdentityIso (e : FramedSquareZeroExtension S M) :
    e.pushout (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) ≅ e where
  hom := pushoutIdentityHom e
  inv := pushoutIdentityInv e
  hom_inv_id := by
    apply pushoutHom_ext e LinearMap.id
    change (pushoutRelativeHom e LinearMap.id).hom ≫
      ((pushoutIdentityHom e).hom ≫ (pushoutIdentityInv e).hom) =
        (pushoutRelativeHom e LinearMap.id).hom ≫ 𝟙 _
    rw [← Category.assoc, pushoutIdentityHom_comp_hom, Category.id_comp, Category.comp_id]
    simpa only [pushoutIdentityInv] using
      RelativeHom.toHom_hom (pushoutRelativeHom e LinearMap.id)
  inv_hom_id := by
    apply Hom.ext
    exact pushoutIdentityHom_comp_hom e

@[reassoc]
theorem pushoutCompositionMiddle_comp_hom (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier) :
    (pushoutRelativeHom e φ).hom ≫ (pushoutCompositionMiddle e φ ψ).hom =
      (pushoutRelativeHom e (ψ.comp φ)).hom :=
  pushoutDescRelative_comp_hom e φ ψ (pushoutRelativeHom e (ψ.comp φ))

@[reassoc]
theorem pushoutCompositionHom_comp_hom (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier) :
    (pushoutRelativeHom (e.pushout φ) ψ).hom ≫ (pushoutCompositionHom e φ ψ).hom =
      (pushoutCompositionMiddle e φ ψ).hom :=
  pushoutDesc_comp_hom (e.pushout φ) ψ (pushoutCompositionMiddle e φ ψ)

@[reassoc]
theorem pushoutCompositionInv_comp_hom (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier) :
    (pushoutRelativeHom e (ψ.comp φ)).hom ≫ (pushoutCompositionInv e φ ψ).hom =
      (pushoutRelativeHom e φ).hom ≫ (pushoutRelativeHom (e.pushout φ) ψ).hom :=
  pushoutDesc_comp_hom e (ψ.comp φ)
    ((pushoutRelativeHom e φ).comp (pushoutRelativeHom (e.pushout φ) ψ))

/-- The middle comparison followed by the reverse map is the canonical second inclusion. -/
theorem pushoutCompositionMiddle_comp_inv (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier) :
    (pushoutCompositionMiddle e φ ψ).comp (RelativeHom.ofHom (pushoutCompositionInv e φ ψ)) =
      pushoutRelativeHom (e.pushout φ) ψ := by
  apply pushoutRelativeHom_ext e φ ψ
  change (pushoutRelativeHom e φ).hom ≫
      ((pushoutCompositionMiddle e φ ψ).hom ≫ (pushoutCompositionInv e φ ψ).hom) =
    (pushoutRelativeHom e φ).hom ≫ (pushoutRelativeHom (e.pushout φ) ψ).hom
  rw [← Category.assoc, pushoutCompositionMiddle_comp_hom, pushoutCompositionInv_comp_hom]

/-- Iterated coefficient pushout is the pushout along the actual composite coefficient map. -/
def pushoutCompositionIso (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier) :
    (e.pushout φ).pushout ψ ≅ e.pushout (ψ.comp φ) where
  hom := pushoutCompositionHom e φ ψ
  inv := pushoutCompositionInv e φ ψ
  hom_inv_id := by
    apply pushoutHom_ext (e.pushout φ) ψ
    change (pushoutRelativeHom (e.pushout φ) ψ).hom ≫
        ((pushoutCompositionHom e φ ψ).hom ≫ (pushoutCompositionInv e φ ψ).hom) =
      (pushoutRelativeHom (e.pushout φ) ψ).hom ≫ 𝟙 _
    rw [← Category.assoc, pushoutCompositionHom_comp_hom]
    exact (congrArg RelativeHom.hom (pushoutCompositionMiddle_comp_inv e φ ψ)).trans
      (Category.comp_id _).symm
  inv_hom_id := by
    apply pushoutHom_ext e (ψ.comp φ)
    change (pushoutRelativeHom e (ψ.comp φ)).hom ≫
        ((pushoutCompositionInv e φ ψ).hom ≫ (pushoutCompositionHom e φ ψ).hom) =
      (pushoutRelativeHom e (ψ.comp φ)).hom ≫ 𝟙 _
    rw [← Category.assoc, pushoutCompositionInv_comp_hom, Category.assoc,
      pushoutCompositionHom_comp_hom, pushoutCompositionMiddle_comp_hom, Category.comp_id]

@[reassoc]
theorem pushoutReframeHom_comp_hom (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) :
    (pushoutRelativeHom e α.toLinearMap).hom ≫ (pushoutReframeHom e α).hom = 𝟙 e.E :=
  pushoutDesc_comp_hom e α.toLinearMap (relativeReframe e α)

/-- Coefficient pushout by a linear equivalence is the existing coefficient reframe. -/
def pushoutReframeIso (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) : e.pushout α.toLinearMap ≅ e.reframe α where
  hom := pushoutReframeHom e α
  inv := pushoutReframeInv e α
  hom_inv_id := by
    apply pushoutHom_ext e α.toLinearMap
    let c : e.E ⟶ (e.pushout α.toLinearMap).E := (pushoutRelativeHom e α.toLinearMap).hom
    let a : (e.pushout α.toLinearMap).E ⟶ e.E := (pushoutReframeHom e α).hom
    let i : e.E ⟶ (e.pushout α.toLinearMap).E := (pushoutReframeInv e α).hom
    change c ≫ (a ≫ i) = c ≫ 𝟙 (e.pushout α.toLinearMap).E
    have hcomp : c ≫ a = 𝟙 e.E := pushoutReframeHom_comp_hom e α
    have hi : i = c := rfl
    calc
      c ≫ (a ≫ i) = (c ≫ a) ≫ i := (Category.assoc _ _ _).symm
      _ = (𝟙 e.E) ≫ i := congrArg (fun q : e.E ⟶ e.E => q ≫ i) hcomp
      _ = i := Category.id_comp i
      _ = c := hi
      _ = c ≫ 𝟙 (e.pushout α.toLinearMap).E := (Category.comp_id c).symm
  inv_hom_id := by
    apply Hom.ext
    exact pushoutReframeHom_comp_hom e α

/-- Changing a coefficient framing also transports the existing framed algebra maps. -/
def pushoutReframeMap (α : M.carrier ≃ₗ[↥S] N.carrier)
    {e f : FramedSquareZeroExtension S M} (h : Hom e f) : Hom (e.reframe α) (f.reframe α) where
  hom := h.hom
  comm := h.comm
  frame x hx := congrArg α (h.frame x hx)

def pushoutReframeFunctor (α : M.carrier ≃ₗ[↥S] N.carrier) :
    FramedSquareZeroExtension S M ⥤ FramedSquareZeroExtension S N where
  obj e := e.reframe α
  map h := pushoutReframeMap α h
  map_id e := by apply Hom.ext; rfl
  map_comp h i := by apply Hom.ext; rfl

/-- The actual identity-coefficient isomorphisms are natural in framed algebra maps. -/
def pushoutFunctorIdentityIso :
    pushoutFunctor (S := S) (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) ≅
      𝟭 (FramedSquareZeroExtension S M) :=
  NatIso.ofComponents pushoutIdentityIso (by
    intro e f h
    apply pushoutHom_ext e LinearMap.id
    change (pushoutRelativeHom e LinearMap.id).hom ≫
        ((pushoutMap LinearMap.id h).hom ≫ (pushoutIdentityHom f).hom) =
      (pushoutRelativeHom e LinearMap.id).hom ≫ ((pushoutIdentityHom e).hom ≫ h.hom)
    rw [← Category.assoc, pushoutMap_comp_hom, Category.assoc,
      pushoutIdentityHom_comp_hom, Category.comp_id, ← Category.assoc,
      pushoutIdentityHom_comp_hom, Category.id_comp])

/-- The two-step coefficient-composition isomorphism is natural in the original extension. -/
def pushoutFunctorCompositionIso (φ : M.carrier →ₗ[↥S] N.carrier)
    (ψ : N.carrier →ₗ[↥S] P.carrier) :
    pushoutFunctor φ ⋙ pushoutFunctor ψ ≅ pushoutFunctor (ψ.comp φ) :=
  NatIso.ofComponents (fun e => pushoutCompositionIso e φ ψ) (by
    intro e f h
    have hi : (RelativeHom.ofHom (pushoutMap φ h)).comp (pushoutCompositionMiddle f φ ψ) =
        (pushoutCompositionMiddle e φ ψ).comp (RelativeHom.ofHom (pushoutMap (ψ.comp φ) h)) := by
      apply pushoutRelativeHom_ext e φ ψ
      change (pushoutRelativeHom e φ).hom ≫
          ((pushoutMap φ h).hom ≫ (pushoutCompositionMiddle f φ ψ).hom) =
        (pushoutRelativeHom e φ).hom ≫
          ((pushoutCompositionMiddle e φ ψ).hom ≫ (pushoutMap (ψ.comp φ) h).hom)
      rw [← Category.assoc, pushoutMap_comp_hom, Category.assoc,
        pushoutCompositionMiddle_comp_hom, ← Category.assoc,
        pushoutCompositionMiddle_comp_hom, pushoutMap_comp_hom]
    apply pushoutHom_ext (e.pushout φ) ψ
    change (pushoutRelativeHom (e.pushout φ) ψ).hom ≫
        ((pushoutMap ψ (pushoutMap φ h)).hom ≫ (pushoutCompositionHom f φ ψ).hom) =
      (pushoutRelativeHom (e.pushout φ) ψ).hom ≫
        ((pushoutCompositionHom e φ ψ).hom ≫ (pushoutMap (ψ.comp φ) h).hom)
    rw [← Category.assoc, pushoutMap_comp_hom, Category.assoc,
      pushoutCompositionHom_comp_hom, ← Category.assoc, pushoutCompositionHom_comp_hom]
    exact congrArg RelativeHom.hom hi)

/-- For a coefficient linear equivalence, the existing reframing functor is the pushout functor. -/
def pushoutFunctorReframeIso (α : M.carrier ≃ₗ[↥S] N.carrier) :
    pushoutFunctor α.toLinearMap ≅ pushoutReframeFunctor α :=
  NatIso.ofComponents (fun e => pushoutReframeIso e α) (by
    intro e f h
    apply pushoutHom_ext e α.toLinearMap
    let c : e.E ⟶ (e.pushout α.toLinearMap).E := (pushoutRelativeHom e α.toLinearMap).hom
    let d : f.E ⟶ (f.pushout α.toLinearMap).E := (pushoutRelativeHom f α.toLinearMap).hom
    let p : (e.pushout α.toLinearMap).E ⟶ (f.pushout α.toLinearMap).E :=
      (pushoutMap α.toLinearMap h).hom
    let a : (e.pushout α.toLinearMap).E ⟶ e.E := (pushoutReframeHom e α).hom
    let b : (f.pushout α.toLinearMap).E ⟶ f.E := (pushoutReframeHom f α).hom
    let h₀ : e.E ⟶ f.E := h.hom
    change c ≫ (p ≫ b) = c ≫ (a ≫ h₀)
    have hp : c ≫ p = h₀ ≫ d := pushoutMap_comp_hom α.toLinearMap h
    have he : c ≫ a = 𝟙 e.E := pushoutReframeHom_comp_hom e α
    have hf : d ≫ b = 𝟙 f.E := pushoutReframeHom_comp_hom f α
    calc
      c ≫ (p ≫ b) = (c ≫ p) ≫ b := (Category.assoc _ _ _).symm
      _ = (h₀ ≫ d) ≫ b :=
        congrArg (fun q : e.E ⟶ (f.pushout α.toLinearMap).E => q ≫ b) hp
      _ = h₀ ≫ (d ≫ b) := Category.assoc _ _ _
      _ = h₀ ≫ 𝟙 f.E := congrArg (fun q : f.E ⟶ f.E => h₀ ≫ q) hf
      _ = h₀ := Category.comp_id h₀
      _ = (𝟙 e.E) ≫ h₀ := (Category.id_comp h₀).symm
      _ = (c ≫ a) ≫ h₀ := congrArg (fun q : e.E ⟶ e.E => q ≫ h₀) he.symm
      _ = c ≫ (a ≫ h₀) := Category.assoc _ _ _)

end CommAlgCat.FramedSquareZeroExtension
