/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.RelativeHomTorsorComposition
public import Mathlib.Algebra.Algebra.Tower

/-!
# Actual relative maps of split framed extensions

Mathlib's native trivial square-zero extension map supplies the reference
relative map `(s,m) ↦ (s,φ(m))` for an arbitrary coefficient linear map.
The general relative-map torsor then identifies all relative maps between
these split extensions with native target-valued derivations.

The literal formula is `(s,m) ↦ (s,φ(m)+d(s))`. Composition retains the actual
coefficient maps and transports the first derivation by the second coefficient
map. The general torsor APIs themselves do not require split extensions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.RelativeHom

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N P : ModuleCat.{u} ↥S}

/-- The native trivial square-zero coefficient map is an actual relative framed map. -/
def splitMap (φ : M.carrier →ₗ[↥S] N.carrier) :
    RelativeHom φ (split S M) (split S N) := by
  letI : Module (↥S)ᵐᵒᵖ M.carrier :=
    Module.compHom M.carrier (RingEquiv.toOpposite ↥S).symm.toRingHom
  letI : IsCentralScalar ↥S M.carrier := ⟨fun _ _ => rfl⟩
  letI : Module (↥S)ᵐᵒᵖ N.carrier :=
    Module.compHom N.carrier (RingEquiv.toOpposite ↥S).symm.toRingHom
  letI : IsCentralScalar ↥S N.carrier := ⟨fun _ _ => rfl⟩
  let f : TrivSqZeroExt ↥S M.carrier →ₐ[k] TrivSqZeroExt ↥S N.carrier :=
    (TrivSqZeroExt.map φ).restrictScalars k
  refine
    { hom := CommAlgCat.ofHom f
      comm := ?_
      frame := ?_ }
  · apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    change (f x).fst = x.fst
    exact TrivSqZeroExt.fst_map φ x
  · intro x hx
    change (f x.val).snd = φ x.val.snd
    exact TrivSqZeroExt.snd_map φ x.val

/-- The native relative split map retains both literal coordinates. -/
@[simp]
theorem splitMap_apply (φ : M.carrier →ₗ[↥S] N.carrier) (x : ↥(split S M).E) :
    (splitMap φ).hom.hom x = ((x.fst, φ x.snd) : ↥(split S N).E) := by
  letI : Module (↥S)ᵐᵒᵖ M.carrier :=
    Module.compHom M.carrier (RingEquiv.toOpposite ↥S).symm.toRingHom
  letI : IsCentralScalar ↥S M.carrier := ⟨fun _ _ => rfl⟩
  letI : Module (↥S)ᵐᵒᵖ N.carrier :=
    Module.compHom N.carrier (RingEquiv.toOpposite ↥S).symm.toRingHom
  letI : IsCentralScalar ↥S N.carrier := ⟨fun _ _ => rfl⟩
  change TrivSqZeroExt.map φ x = ((x.fst, φ x.snd) : TrivSqZeroExt ↥S N.carrier)
  apply TrivSqZeroExt.ext
  · exact TrivSqZeroExt.fst_map φ x
  · exact TrivSqZeroExt.snd_map φ x

/-- The identity coefficient map gives the actual identity relative split map. -/
@[simp]
theorem splitMap_id :
    splitMap (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) = id (split S M) := by
  apply RelativeHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (splitMap (LinearMap.id : M.carrier →ₗ[↥S] M.carrier)).hom.hom x = x
  apply TrivSqZeroExt.ext <;>
    simp only [splitMap_apply, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, LinearMap.id_apply]

/-- Native relative split maps compose with their actual coefficient maps. -/
@[simp]
theorem splitMap_comp (φ : M.carrier →ₗ[↥S] N.carrier)
    (ψ : N.carrier →ₗ[↥S] P.carrier) :
    (splitMap φ).comp (splitMap ψ) = splitMap (ψ.comp φ) := by
  apply RelativeHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (splitMap ψ).hom.hom ((splitMap φ).hom.hom x) =
    (splitMap (ψ.comp φ)).hom.hom x
  simp only [splitMap_apply, LinearMap.comp_apply,
    TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk]

/-- The reference coefficient map preserves the actual canonical split sections. -/
theorem splitMap_section (φ : M.carrier →ₗ[↥S] N.carrier) :
    splitSection S M ≫ (splitMap φ).hom = splitSection S N := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro s
  change (splitMap φ).hom.hom ((s, 0) : ↥(split S M).E) =
    ((s, 0) : ↥(split S N).E)
  simp only [splitMap_apply, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, map_zero]

/-- The reference coefficient map carries a literal kernel pair through its coefficient map. -/
@[simp]
theorem splitMap_inr (φ : M.carrier →ₗ[↥S] N.carrier) (m : M.carrier) :
    (splitMap φ).hom.hom ((0, m) : ↥(split S M).E) =
      ((0, φ m) : ↥(split S N).E) := by
  exact splitMap_apply φ ((0, m) : ↥(split S M).E)

/-- A native derivation translates the actual reference coefficient map of split extensions. -/
def splitTranslate (φ : M.carrier →ₗ[↥S] N.carrier) (d : Derivation k ↥S N.carrier) :
    RelativeHom φ (split S M) (split S N) :=
  d +ᵥ splitMap φ

/-- The actual translated split map has the literal coefficient-and-derivation formula. -/
@[simp]
theorem splitTranslate_apply (φ : M.carrier →ₗ[↥S] N.carrier)
    (d : Derivation k ↥S N.carrier) (x : ↥(split S M).E) :
    (splitTranslate φ d).hom.hom x = ((x.fst, φ x.snd + d x.fst) : ↥(split S N).E) := by
  rw [splitTranslate, derivation_vadd_apply, splitMap_apply]
  change ((x.fst, φ x.snd) : TrivSqZeroExt ↥S N.carrier) + TrivSqZeroExt.inr (d x.fst) = _
  apply TrivSqZeroExt.ext <;> simp

/-- Zero translation recovers the actual native coefficient reference map. -/
@[simp]
theorem splitTranslate_zero (φ : M.carrier →ₗ[↥S] N.carrier) :
    splitTranslate φ (0 : Derivation k ↥S N.carrier) = splitMap φ :=
  zero_vadd _ _

/-- All actual relative split maps are described by native target-valued derivations. -/
def splitDerivationEquiv (φ : M.carrier →ₗ[↥S] N.carrier) :
    RelativeHom φ (split S M) (split S N) ≃ Derivation k ↥S N.carrier :=
  derivationEquivOf (splitMap φ)

/-- The native split-coordinate equivalence measures the actual reference difference. -/
@[simp]
theorem splitDerivationEquiv_apply (φ : M.carrier →ₗ[↥S] N.carrier)
    (r : RelativeHom φ (split S M) (split S N)) :
    splitDerivationEquiv φ r = (r -ᵥ splitMap φ : Derivation k ↥S N.carrier) := rfl

/-- Inverse split coordinates give the actual coefficient-and-derivation map. -/
@[simp]
theorem splitDerivationEquiv_symm_apply (φ : M.carrier →ₗ[↥S] N.carrier)
    (d : Derivation k ↥S N.carrier) :
    (splitDerivationEquiv φ).symm d = splitTranslate φ d := rfl

/-- Every actual relative map of split extensions is its native derivation translation. -/
theorem eq_splitTranslate (φ : M.carrier →ₗ[↥S] N.carrier)
    (r : RelativeHom φ (split S M) (split S N)) :
    r = splitTranslate φ (splitDerivationEquiv φ r) :=
  ((splitDerivationEquiv φ).symm_apply_apply r).symm

/-- The complete literal normal form of any actual relative split map. -/
theorem apply_eq_split_coordinates (φ : M.carrier →ₗ[↥S] N.carrier)
    (r : RelativeHom φ (split S M) (split S N)) (x : ↥(split S M).E) :
    r.hom.hom x = ((x.fst, φ x.snd + splitDerivationEquiv φ r x.fst) : ↥(split S N).E) := by
  have h := splitTranslate_apply φ (splitDerivationEquiv φ r) x
  rw [← eq_splitTranslate φ r] at h
  exact h

/-- Relative split composition retains its actual coefficient maps and native
derivation transport. -/
theorem splitTranslate_comp (φ : M.carrier →ₗ[↥S] N.carrier)
    (ψ : N.carrier →ₗ[↥S] P.carrier)
    (d₁ : Derivation k ↥S N.carrier) (d₂ : Derivation k ↥S P.carrier) :
    (splitTranslate φ d₁).comp (splitTranslate ψ d₂) =
      splitTranslate (ψ.comp φ) (ψ.compDer d₁ + d₂) := by
  change (d₁ +ᵥ splitMap φ).comp (d₂ +ᵥ splitMap ψ) =
    (ψ.compDer d₁ + d₂) +ᵥ splitMap (ψ.comp φ)
  rw [derivation_vadd_comp_derivation_vadd, splitMap_comp]

end CommAlgCat.FramedSquareZeroExtension.RelativeHom
