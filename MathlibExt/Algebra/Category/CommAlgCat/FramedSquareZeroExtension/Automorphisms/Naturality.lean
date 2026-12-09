/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.Equivalence
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PushoutNaturality
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackNaturality

/-!
# Naturality of framed extension derivations

Coefficient pushout transports the derivation of a framed endomorphism by
the native composition with its coefficient linear map. Base pullback
transports it by precomposition with the actual ground-ring algebra map,
with values in the native restricted coefficient module.

The algebra-map transport uses `Derivation.compAlgebraMap` for the algebra
structure induced by the map. The native comparison for successive scalar
restrictions identifies its ground-ring coefficient action with the action
on the pullback coefficients. These constructions commute with the actual
pushout and pullback functors, including their maps on automorphism groups.
All coefficient and algebra maps are arbitrary.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S S' S'' : CommAlgCat.{u} k}
  {M N : ModuleCat.{u} ↥S}

/-- The native scalar-restriction comparison regards the identity on coefficients
as a ground-ring linear map into the exact pullback coefficient module. -/
def basePullbackCoefficientKLinear (f : S' ⟶ S) :
    M.carrier →ₗ[k] ((ModuleCat.restrictScalars f.hom.toRingHom).obj M).carrier :=
  (ModuleCat.restrictScalarsComp'App (algebraMap k ↥S') f.hom.toRingHom
    (algebraMap k ↥S) (by
      apply RingHom.ext
      intro a
      exact (f.hom.commutes a).symm) M).hom.hom

/-- The native coefficient comparison retains each literal coefficient value. -/
@[simp]
theorem basePullbackCoefficientKLinear_apply (f : S' ⟶ S) (m : M.carrier) :
    basePullbackCoefficientKLinear (M := M) f m = m := rfl

/-- Precomposition by the actual algebra map, followed by the native scalar
restriction comparison, transports derivations to the pullback coefficients. -/
def basePullbackDerivation (f : S' ⟶ S) :
    Derivation k ↥S M.carrier →ₗ[k]
      Derivation k ↥S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M).carrier where
  toFun d := by
    letI : Algebra ↥S' ↥S := f.hom.toRingHom.toAlgebra
    letI : IsScalarTower k ↥S' ↥S := IsScalarTower.of_algHom f.hom
    letI : Module ↥S' M.carrier := Module.compHom M.carrier f.hom.toRingHom
    letI : Module k M.carrier := Module.compHom M.carrier (algebraMap k ↥S)
    letI : IsScalarTower ↥S' ↥S M.carrier :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let D : Derivation k ↥S' M.carrier := d.compAlgebraMap ↥S'
    exact
      { toLinearMap := (basePullbackCoefficientKLinear (M := M) f).comp D.toLinearMap
        map_one_eq_zero' := by
          change D 1 = 0
          exact D.map_one_eq_zero
        leibniz' a b := by
          change D (a * b) = f.hom a • D b + f.hom b • D a
          exact D.leibniz a b }
  map_add' d₁ d₂ := by
    apply Derivation.ext
    intro s
    rfl
  map_smul' a d := by
    apply Derivation.ext
    intro s
    exact (basePullbackCoefficientKLinear (M := M) f).map_smul a (d (f.hom s))

/-- Pullback of a derivation evaluates by the literal algebra-map precomposition. -/
@[simp]
theorem basePullbackDerivation_apply (f : S' ⟶ S)
    (d : Derivation k ↥S M.carrier) (s : ↥S') :
    basePullbackDerivation f d s = d (f.hom s) := rfl

/-- Identity pullback recovers a derivation through the actual identity
restriction comparison on coefficients. -/
@[simp]
theorem basePullbackDerivation_id (d : Derivation k ↥S M.carrier) :
    (basePullbackIdentityCoefficient M).hom.hom.compDer
      (basePullbackDerivation (𝟙 S) d) = d := by
  apply Derivation.ext
  intro s
  rfl

/-- Successive algebra-map precompositions agree through the actual native
comparison from composite to successive coefficient restriction. -/
theorem basePullbackDerivation_comp (f : S' ⟶ S) (g : S'' ⟶ S')
    (d : Derivation k ↥S M.carrier) :
    (basePullbackCompositionCoefficient M f g).hom.hom.compDer
      (basePullbackDerivation (g ≫ f) d) =
        basePullbackDerivation g (basePullbackDerivation f d) := by
  apply Derivation.ext
  intro s
  rfl

/-- Algebra-map precomposition commutes with an arbitrary coefficient map,
using its actual image under native restriction of scalars. -/
theorem basePullbackDerivation_compDer (f : S' ⟶ S)
    (φ : M.carrier →ₗ[↥S] N.carrier) (d : Derivation k ↥S M.carrier) :
    basePullbackDerivation f (φ.compDer d) =
      ((ModuleCat.restrictScalars f.hom.toRingHom).map
        (ModuleCat.ofHom (X := M) (Y := N) φ)).hom.compDer
          (basePullbackDerivation f d) := by
  apply Derivation.ext
  intro s
  rfl

/-- The pullback coefficient inclusion has the original framed first coordinate
and zero new base coordinate. -/
@[simp]
theorem basePullback_framingInclusion_val (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S)
    (m : ((ModuleCat.restrictScalars f.hom.toRingHom).obj M).carrier) :
    ((e.basePullback f).framingInclusion m).val = (e.framingInclusion m, 0) :=
  e.basePullback_kerIso_symm_val f m

namespace Hom

/-- The actual coefficient pushout of a derivation endomorphism is the
endomorphism of the native coefficient-composed derivation. -/
@[simp]
theorem pushout_ofDerivation (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (d : Derivation k ↥S M.carrier) :
    (pushoutFunctor φ).map (ofDerivation e d) =
      ofDerivation (e.pushout φ) (φ.compDer d) := by
  change pushoutMap φ (ofDerivation e d) = ofDerivation (e.pushout φ) (φ.compDer d)
  apply pushoutHom_ext e φ
  rw [pushoutMap_comp_hom]
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (e.pushoutRelativeHom φ).hom.hom ((ofDerivation e d).hom.hom x) =
    (ofDerivation (e.pushout φ) (φ.compDer d)).hom.hom
      ((e.pushoutRelativeHom φ).hom.hom x)
  rw [ofDerivation_apply e d, map_add,
    ofDerivation_apply (e.pushout φ) (φ.compDer d),
    (e.pushoutRelativeHom φ).map_proj]
  change (e.pushoutRelativeHom φ).hom.hom x +
      (e.pushoutRelativeHom φ).hom.hom (e.framingInclusion (d (e.proj.hom x))) =
    (e.pushoutRelativeHom φ).hom.hom x +
      (e.pushout φ).framingInclusion (φ (d (e.proj.hom x)))
  exact congrArg (fun y : ↥(e.pushout φ).E => (e.pushoutRelativeHom φ).hom.hom x + y)
    ((e.pushoutRelativeHom φ).map_kerIso_symm (d (e.proj.hom x)))

/-- The derivation of the actual coefficient pushout map is its native
composition with the given coefficient linear map. -/
@[simp]
theorem toDerivation_pushout (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (h : e ⟶ e) :
    ((pushoutFunctor φ).map h).toDerivation = φ.compDer h.toDerivation := by
  have hmap := pushout_ofDerivation e φ h.toDerivation
  have hinput := congrArg (fun q : e ⟶ e => (pushoutFunctor φ).map q)
    (ofDerivation_toDerivation h)
  have hout : (show e.pushout φ ⟶ e.pushout φ from (pushoutFunctor φ).map h) =
      ofDerivation (e.pushout φ) (φ.compDer h.toDerivation) := hinput.symm.trans hmap
  exact (congrArg (toDerivation (e := e.pushout φ)) hout).trans
    (toDerivation_ofDerivation (e.pushout φ) (φ.compDer h.toDerivation))

/-- The endomorphism equivalence commutes with arbitrary coefficient pushout. -/
@[simp]
theorem derivationEquiv_pushout (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (h : e ⟶ e) :
    derivationEquiv (e.pushout φ) ((pushoutFunctor φ).map h) =
      φ.compDer (derivationEquiv e h) :=
  toDerivation_pushout e φ h

/-- The actual compatible-pair pullback of a derivation endomorphism is the
endomorphism of the native algebra-map precomposition. -/
@[simp]
theorem basePullback_ofDerivation (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (d : Derivation k ↥S M.carrier) :
    (basePullbackFunctor f).map (ofDerivation e d) =
      ofDerivation (e.basePullback f) (basePullbackDerivation f d) := by
  change basePullbackMap f (ofDerivation e d) =
    ofDerivation (e.basePullback f) (basePullbackDerivation f d)
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  let y : ↥(e.basePullbackRing f) := x
  have hx : e.proj.hom y.val.1 = f.hom y.val.2 := y.property
  apply Subtype.ext
  change ((basePullbackMap f (ofDerivation e d)).hom.hom x).val =
    ((ofDerivation (e.basePullback f) (basePullbackDerivation f d)).hom.hom x).val
  rw [basePullbackMap_val,
    ofDerivation_apply (e.basePullback f) (basePullbackDerivation f d) x]
  have hframe : ((e.basePullback f).framingInclusion
      (basePullbackDerivation f d y.val.2)).val =
      (e.framingInclusion (d (f.hom y.val.2)), (0 : ↥S')) :=
    (basePullback_framingInclusion_val e f _).trans
      (congrArg (fun m : M.carrier => (e.framingInclusion m, (0 : ↥S')))
        (basePullbackDerivation_apply f d y.val.2))
  change ((ofDerivation e d).hom.hom y.val.1, y.val.2) =
    y.val + ((e.basePullback f).framingInclusion
      (basePullbackDerivation f d y.val.2)).val
  rw [hframe]
  apply Prod.ext
  · change (ofDerivation e d).hom.hom y.val.1 =
      y.val.1 + e.framingInclusion (d (f.hom y.val.2))
    rw [ofDerivation_apply e d, hx]
  · change y.val.2 = y.val.2 + 0
    exact (add_zero y.val.2).symm

/-- The derivation of an actual pullback map is algebra-map precomposition
with values in the exact restricted coefficient module. -/
@[simp]
theorem toDerivation_basePullback (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (h : e ⟶ e) :
    ((basePullbackFunctor f).map h).toDerivation =
      basePullbackDerivation f h.toDerivation := by
  have hmap := basePullback_ofDerivation e f h.toDerivation
  have hinput := congrArg (fun q : e ⟶ e => (basePullbackFunctor f).map q)
    (ofDerivation_toDerivation h)
  have hout : (show e.basePullback f ⟶ e.basePullback f from
      (basePullbackFunctor f).map h) =
      ofDerivation (e.basePullback f) (basePullbackDerivation f h.toDerivation) :=
    hinput.symm.trans hmap
  exact (congrArg (toDerivation (e := e.basePullback f)) hout).trans
    (toDerivation_ofDerivation (e.basePullback f) (basePullbackDerivation f h.toDerivation))

/-- The endomorphism equivalence commutes with arbitrary algebra pullback. -/
@[simp]
theorem derivationEquiv_basePullback (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (h : e ⟶ e) :
    derivationEquiv (e.basePullback f) ((basePullbackFunctor f).map h) =
      basePullbackDerivation f (derivationEquiv e h) :=
  toDerivation_basePullback e f h

end Hom

namespace End

/-- The native endomorphism group description commutes with coefficient pushout. -/
@[simp]
theorem derivationMulEquiv_pushout (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (h : CategoryTheory.End e) :
    derivationMulEquiv (e.pushout φ) ((pushoutFunctor φ).mapEnd e h) =
      Multiplicative.ofAdd (φ.compDer (derivationMulEquiv e h).toAdd) :=
  congrArg Multiplicative.ofAdd (Hom.toDerivation_pushout e φ h.asHom)

/-- The native endomorphism group description commutes with algebra pullback. -/
@[simp]
theorem derivationMulEquiv_basePullback (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (h : CategoryTheory.End e) :
    derivationMulEquiv (e.basePullback f) ((basePullbackFunctor f).mapEnd e h) =
      Multiplicative.ofAdd (basePullbackDerivation f (derivationMulEquiv e h).toAdd) :=
  congrArg Multiplicative.ofAdd (Hom.toDerivation_basePullback e f h.asHom)

end End

namespace Aut

/-- The native automorphism map of coefficient pushout transports the
automorphism of a derivation by the actual coefficient linear map. -/
@[simp]
theorem pushout_ofDerivation (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (d : Derivation k ↥S M.carrier) :
    (pushoutFunctor φ).mapAut e (ofDerivation e d) =
      ofDerivation (e.pushout φ) (φ.compDer d) := by
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  exact Hom.pushout_ofDerivation e φ d

/-- The native automorphism map of algebra pullback transports the
automorphism of a derivation by the actual algebra-map precomposition. -/
@[simp]
theorem basePullback_ofDerivation (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (d : Derivation k ↥S M.carrier) :
    (basePullbackFunctor f).mapAut e (ofDerivation e d) =
      ofDerivation (e.basePullback f) (basePullbackDerivation f d) := by
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  exact Hom.basePullback_ofDerivation e f d

/-- The derivation of the pushed-out native automorphism is its native
coefficient-composed derivation. -/
@[simp]
theorem toDerivation_pushout (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (a : CategoryTheory.Aut e) :
    CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation ((pushoutFunctor φ).mapAut e a) =
      φ.compDer (CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a) :=
  Hom.toDerivation_pushout e φ a.asIso.hom

/-- The derivation of the pulled-back native automorphism is its native
algebra-map precomposition. -/
@[simp]
theorem toDerivation_basePullback (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (a : CategoryTheory.Aut e) :
    CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation
        ((basePullbackFunctor f).mapAut e a) =
      basePullbackDerivation f (CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a) :=
  Hom.toDerivation_basePullback e f a.asIso.hom

/-- The native automorphism group description commutes with coefficient pushout. -/
@[simp]
theorem derivationMulEquiv_pushout (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (a : CategoryTheory.Aut e) :
    derivationMulEquiv (e.pushout φ) ((pushoutFunctor φ).mapAut e a) =
      Multiplicative.ofAdd (φ.compDer (derivationMulEquiv e a).toAdd) :=
  congrArg Multiplicative.ofAdd (toDerivation_pushout e φ a)

/-- The native automorphism group description commutes with algebra pullback. -/
@[simp]
theorem derivationMulEquiv_basePullback (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (a : CategoryTheory.Aut e) :
    derivationMulEquiv (e.basePullback f) ((basePullbackFunctor f).mapAut e a) =
      Multiplicative.ofAdd (basePullbackDerivation f (derivationMulEquiv e a).toAdd) :=
  congrArg Multiplicative.ofAdd (toDerivation_basePullback e f a)

end Aut

end CommAlgCat.FramedSquareZeroExtension
