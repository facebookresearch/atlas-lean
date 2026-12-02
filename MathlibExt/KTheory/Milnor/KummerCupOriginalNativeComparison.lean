/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import MathlibExt.KTheory.Milnor.RetainedOriginalNormResidueComparison
import MathlibExt.FieldTheory.Galois.RetainedRootsOneNativeInjective
import MathlibExt.KTheory.Milnor.RetainedFiniteKummerModularBoundary
import MathlibExt.KTheory.Milnor.RetainedFiniteOneComparisonImage
import MathlibExt.KTheory.Milnor.RetainedNativeOneSymbolScalar
/-!
# Kummer cup and original native norm-residue compatibility

In positive degree, the coefficient-induced cohomology map sends the finite ordered Kummer
symbol, the integral Milnor lift, and the modular Milnor lift to their original native values.

The compatibility proofs are adapted from the repository's formalization of Vladimir Voevodsky,
*Motivic cohomology with Z/2-coefficients* (2003), Publ. Math. IHÉS 98, 59–104,
Introduction, pp. 59–60, equations (1)–(4).

The comparison uses fields `F : Type` (universe zero), as required by
`MilnorK.retainedOriginalNormResidueCohomologyMap`.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory ContinuousCohomology MonoidalCategory
open AlgebraicGeometry.Scheme.DerivedSections.GeometricUnitsRoots
namespace MilnorK
private theorem retainedIntermediateComparedOneImage_comp
    {K L : Type} [Field K] [Field L] [Algebra K L]
    (I : IntermediateField K L) [IsSepClosure K I] (ell degree : ℕ) :
    letI : Algebra K I := IntermediateField.algebra' I
    GaloisUnits.retainedComparedOneImage K I ell degree =
      GaloisUnits.retainedRootsOneNativeMap.{0, 0} K I ell degree ∘
        ConcreteCategory.hom (C := TopModuleCat (ZMod ell))
          (ContinuousCohomology.map.{0, 0, 0}
            (G := I ≃ₐ[K] I) (H := I ≃ₐ[K] I)
            (X := @rootsOfUnityZModRepTensorPowerTopRep K I
              (show Field K from inferInstance).toCommRing
              (IntermediateField.toField I).toCommRing inferInstance ell 1)
            (Y := (ModularDiscreteAction.toTopRep.{0, 0} (m := ell)
              (G := InfiniteGalois.profiniteGalGrp K I)).obj
              (rootsModularTensorPower.{0, 0} K I ell 1))
            (ContinuousMonoidHom.id (I ≃ₐ[K] I))
            (GaloisUnits.retainedRootsTensorPowerTopRepIso K I ell 1).hom degree) := by
  rfl


/-- The prescribed separable closure has its actual Galois action. -/
private local instance retainedOneNormResidueGalois (F : Type) [Field F] : IsGalois F (SeparableClosure F) :=
  IsSepClosure.isGalois

/-- Specialize the existing weight-one comparison to the original one-symbol class. -/
private theorem retainedFiniteKummerOne_normalize (F : Type) [Field F] (ell : ℕ)
    (L : FiniteGaloisKummerLayer F) (a : Fin 1 → Fˣ) (d : Fin 1 → Lˣ)
    (hpow : ∀ j, (d j : L) ^ ell = algebraMap F L (a j : F)) :
    ContinuousCohomology.map.{0, 0, 0}
      (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
      (H := SeparableClosure F ≃ₐ[F] SeparableClosure F)
      (ContinuousMonoidHom.id (SeparableClosure F ≃ₐ[F] SeparableClosure F))
      (rootsOfUnityZModRepTensorPowerTopRepOneIso (K := F) (L := SeparableClosure F) ell).hom 1
      (finiteGaloisKummerLayerIteratedCupToContinuous F ell L 0
        (kernelKummerIteratedCupClassZMod F L ell 0 (fun j => (a j : F)) d hpow)) =
    ContinuousCohomology.map.{0, 0, 0}
      (finiteGaloisKummerLayerRestrictionContinuous F L) (finiteGaloisKummerLayerRootsTopRepTransition F ell L) 1
      (groupCohomology.finiteDiscreteCohomologyLinearEquiv
        (rootsOfUnityZModRep (K := F) (L := L) ell) 1
        (kernelKummerH1ClassZMod F L ell (a 0 : F) (d 0) (hpow 0))) := by
  have h := finiteGaloisKummerLayerIteratedCupToContinuous_zero_comparison F ell L
    (kernelKummerH1ClassZMod F L ell (a 0 : F) (d 0) (hpow 0))
  simp only [rootsOfUnityZModRepTensorPowerOneIso_eq_tensorPowObjOneIso,
    rootsOfUnityZModRepTensorPowerContinuousCohomologyOneIso_hom] at h
  convert h using 1 <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem retainedComparedOneImage_comp (F : Type) [Field F] (ell degree : ℕ) :
    GaloisUnits.retainedComparedOneImage F (SeparableClosure F) ell degree =
      GaloisUnits.retainedRootsOneNativeMap.{0, 0} F (SeparableClosure F) ell degree ∘
        ConcreteCategory.hom (retainedOriginalNormResidueCohomologyMap F ell 1 degree) := by
  have h := retainedIntermediateComparedOneImage_comp
    (K := F) (L := AlgebraicClosure F)
    (separableClosure F (AlgebraicClosure F)) ell degree
  unfold retainedOriginalNormResidueCohomologyMap
  set_option backward.dsimp.proofs true in
    dsimp (config := { zetaDelta := true }) only
      [SeparableClosure, ModularDiscreteAction.toTopRep] at h ⊢
  convert h using 1

set_option backward.isDefEq.respectTransparency.types false in
private theorem retainedFiniteOneActualImages (F : Type) [Field F] (ell : ℕ) (hell : IsUnit (ell : F))
    (L : FiniteGaloisKummerLayer F) (a : Fin 1 → Fˣ) (d : Fin 1 → Lˣ)
    (hpow : ∀ i, (d i : L) ^ ell = algebraMap F L (a i : F)) :
    GaloisUnits.retainedComparedOneImage F (SeparableClosure F) ell 1
      (finiteGaloisKummerLayerIteratedCupToContinuous F ell L 0
        (kernelKummerIteratedCupClassZMod F L ell 0
          (fun i => (a i : F)) d hpow)) =
    GaloisUnits.retainedRootsOneNativeMap.{0, 0} F (SeparableClosure F) ell 1
      (OriginalNative.tensorSymbol F (SeparableClosure F) ell hell 1
        (fun i => Additive.ofMul (a i))) := by
  have hleft := retainedFiniteOne_comparisonImage F ell L a d hpow
  have hm := retainedFiniteKummerH1_eq_modular F ell hell L (a 0) (d 0) (hpow 0)
  have hsymbol := retainedNativeOne_symbolScalar F ell hell
    (fun i : Fin 1 => Additive.ofMul (a i))
  set_option backward.dsimp.proofs true in
    dsimp (config := { instances := true, zetaDelta := true }) only
      [GaloisUnits.retainedScalarRootImage, rootsModularCoefficient,
       rootsModularTensorPower, Functor.comp_obj, id, Function.comp,
       Int.instRing, InfiniteGalois.profiniteGalGrp]
      at hleft hm hsymbol ⊢
  have hright := hm.trans hsymbol.symm
  have himages := hleft.trans hright
  exact himages

set_option backward.isDefEq.respectTransparency.types false in
/-- The original finite one-symbol class becomes the actual native tensor
symbol through the genuine retained coefficient comparison. -/
private theorem retainedFiniteOne_normResidue (F : Type) [Field F] (ell : ℕ) (hell : IsUnit (ell : F))
    (L : FiniteGaloisKummerLayer F) (a : Fin 1 → Fˣ) (d : Fin 1 → Lˣ)
    (hpow : ∀ i, (d i : L) ^ ell = algebraMap F L (a i : F)) :
    retainedOriginalNormResidueCohomologyMap F ell 1 1
      (finiteGaloisKummerLayerIteratedCupToContinuous F ell L 0
        (kernelKummerIteratedCupClassZMod F L ell 0
          (fun i => (a i : F)) d hpow)) =
    OriginalNative.tensorSymbol F (SeparableClosure F) ell hell 1
      (fun i => Additive.ofMul (a i)) := by
  let z := finiteGaloisKummerLayerIteratedCupToContinuous F ell L 0
    (kernelKummerIteratedCupClassZMod F L ell 0
      (fun i => (a i : F)) d hpow)
  have hf := congrFun (retainedComparedOneImage_comp F ell 1) z
  have him := retainedFiniteOneActualImages F ell hell L a d hpow
  have hz := hf.symm.trans him
  have hi := GaloisUnits.retainedRootsOneNativeMap_injective F (SeparableClosure F) ell 1
  have heq := hi hz
  exact heq
end MilnorK

namespace GaloisUnits
open scoped TensorProduct


private local instance retainedNormResidueSuccessorGalois
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] : IsGalois k Ω :=
  IsSepClosure.isGalois

/-- On each stored pure tensor the same actual arrow keeps the prefix and
last-root order, using the genuine one-weight inverse unitor. -/
private theorem retainedOriginalNormResidueSuccessorCoefficient_tmul
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell n : ℕ)
    (x : rootsOfUnityZModRepTensorPowerTopRep (K := k) (L := Ω) ell n)
    (a : rootsOfUnityTopRep (K := k) (L := Ω) ell) :
    (retainedRootsTensorPowerTopRepIso k Ω ell (n + 1)).hom.hom
      (x ⊗ₜ[ZMod ell] a) =
    ModularDiscreteAction.homToAdd
      (ModularDiscreteAction.modularPowerMultiply.{0, 0}
        (rootsModularCoefficient.{0, 0} k Ω ell) n 1)
      (ModularDiscreteAction.tensorTmul
        (rootsModularTensorPower.{0, 0} k Ω ell n)
        (rootsModularTensorPower.{0, 0} k Ω ell 1)
        ((retainedRootsTensorPowerTopRepIso k Ω ell n).hom.hom x)
        (((rootsOfUnityZModRepTensorPowerTopRepOneIso (K := k) (L := Ω) ell).inv ≫
          (retainedRootsTensorPowerTopRepIso k Ω ell 1).hom).hom a)) := by
  have h := retainedRootsTensorPowerTopRepIso_succ_tmul k Ω ell n x a
  have h1 := congrArg (fun f => f.hom a)
    (retainedRootsTensorPowerOneCoefficient k Ω ell)
  exact h.trans (congrArg
    (fun b => ModularDiscreteAction.homToAdd
      (ModularDiscreteAction.modularPowerMultiply.{0, 0}
        (rootsModularCoefficient.{0, 0} k Ω ell) n 1)
      (ModularDiscreteAction.tensorTmul
        (rootsModularTensorPower.{0, 0} k Ω ell n)
        (rootsModularTensorPower.{0, 0} k Ω ell 1)
        ((retainedRootsTensorPowerTopRepIso k Ω ell n).hom.hom x) b)) h1.symm)
private local instance retainedNormResidueSuccessorPowerDiscrete
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (ell n : ℕ) :
    DiscreteTopology
      (rootsOfUnityZModRepTensorPowerTopRep (K := k) (L := Ω) ell n) := ⟨rfl⟩
private local instance retainedNormResidueSuccessorRootDiscrete
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (ell : ℕ) :
    DiscreteTopology (rootsOfUnityTopRep (K := k) (L := Ω) ell) := ⟨rfl⟩

private local instance retainedNormResidueSuccessorRepRootDiscrete
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (ell : ℕ) :
    DiscreteTopology
      (rootsOfUnityZModRep (K := k) (L := Ω) ell).discreteTopRep := ⟨rfl⟩

/-- The actual successor coefficient formula holds on every balanced tensor vector. -/
private theorem retainedOriginalNormResidueSuccessorCoefficient_value
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell n : ℕ)
    (z : rootsOfUnityZModRepTensorPowerTopRep (K := k) (L := Ω) ell (n + 1)) :
    (retainedRootsTensorPowerTopRepIso k Ω ell (n + 1)).hom.hom z =
      ModularDiscreteAction.homToAdd
        (ModularDiscreteAction.modularPowerMultiply.{0, 0}
          (rootsModularCoefficient.{0, 0} k Ω ell) n 1)
        ((ModularDiscreteAction.modularNativeTensorCoordinatesIso.{0, 0}
          (rootsModularTensorPower.{0, 0} k Ω ell n)
          (rootsModularTensorPower.{0, 0} k Ω ell 1)).inv.hom
          ((discreteTensorCoefficientMap.{0, 0, 0}
            (G := InfiniteGalois.profiniteGalGrp k Ω)
            (retainedRootsTensorPowerTopRepIso k Ω ell n).hom
            ((rootsOfUnityZModRepTensorPowerTopRepOneIso (K := k) (L := Ω) ell).inv ≫
              (retainedRootsTensorPowerTopRepIso k Ω ell 1).hom)).hom z)) := by
  let P := rootsModularTensorPower.{0, 0} k Ω ell n
  let B := rootsModularTensorPower.{0, 0} k Ω ell 1
  let μ := ModularDiscreteAction.homToAdd
    (ModularDiscreteAction.modularPowerMultiply.{0, 0}
      (rootsModularCoefficient.{0, 0} k Ω ell) n 1)
  let c := (ModularDiscreteAction.modularNativeTensorCoordinatesIso.{0, 0} P B).inv.hom.toAddMonoidHom
  let tf := discreteTensorCoefficientMap.{0, 0, 0}
    (G := InfiniteGalois.profiniteGalGrp k Ω)
    (retainedRootsTensorPowerTopRepIso k Ω ell n).hom
    ((rootsOfUnityZModRepTensorPowerTopRepOneIso (K := k) (L := Ω) ell).inv ≫
      (retainedRootsTensorPowerTopRepIso k Ω ell 1).hom)
  let r := (μ.comp (c.comp tf.hom.toAddMonoidHom)).toZModLinearMap ell
  let l := (retainedRootsTensorPowerTopRepIso k Ω ell (n + 1)).hom.hom.toContinuousLinearMap.toLinearMap
  change l z = r z
  have h : l = r := TensorProduct.ext' fun x a => by
      have he := retainedOriginalNormResidueSuccessorCoefficient_tmul k Ω ell n x a
      have ht := discreteTensorCoefficientMap_tmul.{0, 0, 0}
        (G := InfiniteGalois.profiniteGalGrp k Ω)
        (retainedRootsTensorPowerTopRepIso k Ω ell n).hom
        ((rootsOfUnityZModRepTensorPowerTopRepOneIso (K := k) (L := Ω) ell).inv ≫
          (retainedRootsTensorPowerTopRepIso k Ω ell 1).hom) x a
      have hr : r (x ⊗ₜ[ZMod ell] a) =
          μ (ModularDiscreteAction.tensorTmul P B
            ((retainedRootsTensorPowerTopRepIso k Ω ell n).hom.hom x)
            (((rootsOfUnityZModRepTensorPowerTopRepOneIso (K := k) (L := Ω) ell).inv ≫
              (retainedRootsTensorPowerTopRepIso k Ω ell 1).hom).hom a)) :=
        (congrArg (μ ∘ c) ht).trans rfl
      exact he.trans hr.symm
  exact congrArg (fun f => f z) h

/-- Actual native cup transport through a coefficient tensor presentation. -/
private theorem retainedDiscreteCup_factor
    {R : Type} [CommRing R] [TopologicalSpace R] {G : ProfiniteGrp}
    {A B A' B' W Z : TopRep.{0, 0, 0} R G}
    [DiscreteTopology A] [DiscreteTopology B]
    [DiscreteTopology A'] [DiscreteTopology B']
    (s : W ≅ discreteTensorCoefficient.{0, 0, 0} A B)
    (f : W ⟶ Z) (fx : A ⟶ A') (fy : B ⟶ B')
    (μ : discreteTensorCoefficient.{0, 0, 0} A' B' ⟶ Z)
    (hf : ∀ w : W, f.hom w =
      μ.hom ((discreteTensorCoefficientMap.{0, 0, 0} (G := G) fx fy).hom (s.hom.hom w)))
    (p q : ℕ) (x : continuousCohomology.{0, 0, 0} p A)
    (y : continuousCohomology.{0, 0, 0} q B) :
    ContinuousCohomology.map.{0, 0, 0} (k := R) (G := G) (H := G) (X := W) (Y := Z) (ContinuousMonoidHom.id G) f (p + q)
      (ContinuousCohomology.map.{0, 0, 0} (k := R) (G := G) (H := G) (X := discreteTensorCoefficient.{0, 0, 0} A B) (Y
        := W) (ContinuousMonoidHom.id G) s.inv (p + q)
        (discreteContinuousCup.{0, 0, 0} A B p q x y)) =
    ContinuousCohomology.map.{0, 0, 0} (k := R) (G := G) (H := G) (X := discreteTensorCoefficient.{0, 0, 0} A' B') (Y :=
      Z) (ContinuousMonoidHom.id G) μ (p + q)
      (discreteContinuousCup.{0, 0, 0} A' B' p q
        (ContinuousCohomology.map.{0, 0, 0} (k := R) (G := G) (H := G) (X := A) (Y := A') (ContinuousMonoidHom.id G) fx
          p x)
        (ContinuousCohomology.map.{0, 0, 0} (k := R) (G := G) (H := G) (X := B) (Y := B') (ContinuousMonoidHom.id G) fy
          q y)) := by
  let tf := discreteTensorCoefficientMap.{0, 0, 0} (G := G) fx fy
  have hcoef : s.inv ≫ f = tf ≫ μ := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro t
    have hs : s.hom.hom (s.inv.hom t) = t :=
      congrArg (fun v => v.hom t) s.inv_hom_id
    exact (hf (s.inv.hom t)).trans (congrArg (fun v => μ.hom (tf.hom v)) hs)
  let c := discreteContinuousCup.{0, 0, 0} A B p q x y
  have h1 := (congrArg (fun v => v.hom c)
    (ContinuousCohomology.map_comp.{0, 0, 0} (k := R) (G := G) (H := G) (K := G)
      (X := discreteTensorCoefficient.{0, 0, 0} A B) (Y := W) (Z := Z)
      (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) s.inv f (p + q))).symm
  have h2 := congrArg (fun v => v.hom c)
    (ContinuousCohomology.map_comp.{0, 0, 0} (k := R) (G := G) (H := G) (K := G)
      (X := discreteTensorCoefficient.{0, 0, 0} A B)
      (Y := discreteTensorCoefficient.{0, 0, 0} A' B') (Z := Z)
      (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) tf μ (p + q))
  have h3 := congrArg
    (fun v => ContinuousCohomology.map.{0, 0, 0} (k := R) (G := G) (H := G) (X := discreteTensorCoefficient.{0, 0, 0} A
      B) (Y := Z) (ContinuousMonoidHom.id G) v (p + q) c) hcoef
  have hc := discreteContinuousCup_naturality.{0, 0, 0} (G := G)
    (A := A) (B := B) (A' := A') (B' := B') fx fy p q x y
  exact h1.trans (h3.trans (h2.trans
    (congrArg (ContinuousCohomology.map.{0, 0, 0} (k := R) (G := G) (H := G) (X := discreteTensorCoefficient.{0, 0, 0}
      A' B') (Y := Z) (ContinuousMonoidHom.id G) μ (p + q)) hc)))

/-- The existing native tensor coordinates followed by an actual modular pairing. -/
private def retainedNativeModularPairing
    {m : ℕ} {G : ProfiniteGrp}
    {P B T : ModularDiscreteAction.Coefficient.{0, 0} m G}
    (μ : ModularDiscreteAction.tensorObj.{0, 0} P B ⟶ T) :
    discreteTensorCoefficient.{0, 0, 0} (R := ZMod m) (G := G)
      (ModularDiscreteAction.toTopRep.{0, 0}.obj P)
      (ModularDiscreteAction.toTopRep.{0, 0}.obj B) ⟶
      ModularDiscreteAction.toTopRep.{0, 0}.obj T :=
  (ModularDiscreteAction.modularNativeTensorCoordinatesIso.{0, 0} P B).inv ≫
    ModularDiscreteAction.toTopRep.{0, 0}.map μ

/-- Original target aliases are used by equality elimination, with the pairing unchanged. -/
private def retainedNativeModularPairingOn
    {m : ℕ} {G : ProfiniteGrp}
    {A B Z : TopRep.{0, 0, 0} (ZMod m) G} [DiscreteTopology A] [DiscreteTopology B]
    {P Q T : ModularDiscreteAction.Coefficient.{0, 0} m G}
    (hA : A = ModularDiscreteAction.toTopRep.{0, 0}.obj P)
    (hB : B = ModularDiscreteAction.toTopRep.{0, 0}.obj Q)
    (hZ : Z = ModularDiscreteAction.toTopRep.{0, 0}.obj T)
    (μ : ModularDiscreteAction.tensorObj.{0, 0} P Q ⟶ T) :
    discreteTensorCoefficient.{0, 0, 0} (R := ZMod m) (G := G) A B ⟶ Z := by
  subst A
  subst B
  subst Z
  exact retainedNativeModularPairing μ

/-- The category is carried by the actual second arrow before its predecessor is supplied. -/
private def retainedCompFromRight {C : Type*} [Category C] {X Y Z : C}
    (g : Y ⟶ Z) (f : X ⟶ Y) : X ⟶ Z := f ≫ g

/-- The same original one coefficient arrow with the native group category stated explicitly. -/
private def retainedOriginalNormResidueLastBundledArrow
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell : ℕ) :
    let G := InfiniteGalois.profiniteGalGrp k Ω
    let X : TopRep.{0, 0, 0} (ZMod ell) G := rootsOfUnityTopRep (K := k) (L := Ω) ell
    let Z : TopRep.{0, 0, 0} (ZMod ell) G :=
      ModularDiscreteAction.toTopRep.{0, 0}.obj (rootsModularTensorPower.{0, 0} k Ω ell 1)
    X ⟶ Z := by
  intro G X Z
  exact retainedCompFromRight (C := TopRep.{0, 0, 0} (ZMod ell) G)
    (retainedRootsTensorPowerTopRepIso k Ω ell 1).hom
    (rootsOfUnityZModRepTensorPowerTopRepOneIso (K := k) (L := Ω) ell).inv

/-- The native-category binding preserves every original one coefficient value. -/
private theorem retainedOriginalNormResidueLastBundledArrow_value
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell : ℕ)
    (a : rootsOfUnityTopRep (K := k) (L := Ω) ell) :
    (retainedOriginalNormResidueLastBundledArrow k Ω ell).hom a =
      ((rootsOfUnityZModRepTensorPowerTopRepOneIso (K := k) (L := Ω) ell).inv ≫
        (retainedRootsTensorPowerTopRepIso k Ω ell 1).hom).hom a := rfl

/-- A typed alias of the existing original modular coefficient. -/
private def retainedOriginalNormResidueNativePowerCoefficient
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell n : ℕ) :
    ModularDiscreteAction.Coefficient.{0, 0} ell (InfiniteGalois.profiniteGalGrp k Ω) :=
  rootsModularTensorPower.{0, 0} k Ω ell n

/-- The actual power-arrow target with its native category stored. -/
private def retainedOriginalNormResidueNativePowerTarget
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell n : ℕ) :
    TopRep.{0, 0, 0} (ZMod ell) (InfiniteGalois.profiniteGalGrp k Ω) :=
  (Arrow.mk (T := TopRep.{0, 0, 0} (ZMod ell) (InfiniteGalois.profiniteGalGrp k Ω))
    (retainedRootsTensorPowerTopRepIso k Ω ell n).hom).right

/-- The actual one-composite target with its native category stored. -/
private def retainedOriginalNormResidueNativeLastTarget
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell : ℕ) :
    TopRep.{0, 0, 0} (ZMod ell) (InfiniteGalois.profiniteGalGrp k Ω) :=
  (Arrow.mk (T := TopRep.{0, 0, 0} (ZMod ell) (InfiniteGalois.profiniteGalGrp k Ω))
    (retainedOriginalNormResidueLastBundledArrow k Ω ell)).right

/-- The stored actual power target is the literal original coefficient alias. -/
private theorem retainedOriginalNormResidueNativePowerTarget_eq
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell n : ℕ) :
    retainedOriginalNormResidueNativePowerTarget k Ω ell n =
      ModularDiscreteAction.toTopRep.{0, 0}.obj
        (retainedOriginalNormResidueNativePowerCoefficient k Ω ell n) := by
  rfl

/-- The stored actual last target is the same literal original one coefficient. -/
private theorem retainedOriginalNormResidueNativeLastTarget_eq
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell : ℕ) :
    retainedOriginalNormResidueNativeLastTarget k Ω ell =
      ModularDiscreteAction.toTopRep.{0, 0}.obj
        (retainedOriginalNormResidueNativePowerCoefficient k Ω ell 1) := by
  rfl

private local instance retainedOriginalNormResidueNativePowerTarget_discrete
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell n : ℕ) :
    DiscreteTopology (retainedOriginalNormResidueNativePowerTarget k Ω ell n) := by
  rw [retainedOriginalNormResidueNativePowerTarget_eq]
  infer_instance

private local instance retainedOriginalNormResidueNativeLastTarget_discrete
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell : ℕ) :
    DiscreteTopology (retainedOriginalNormResidueNativeLastTarget k Ω ell) := by
  rw [retainedOriginalNormResidueNativeLastTarget_eq]
  infer_instance

/-- The existing ordered append arrow on the stored original coefficient aliases. -/
private def retainedOriginalNormResidueNativePowerMultiply
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell n : ℕ) :
    ModularDiscreteAction.tensorObj.{0, 0}
      (retainedOriginalNormResidueNativePowerCoefficient k Ω ell n)
      (retainedOriginalNormResidueNativePowerCoefficient k Ω ell 1) ⟶
      retainedOriginalNormResidueNativePowerCoefficient k Ω ell (n + 1) :=
  ModularDiscreteAction.modularPowerMultiply.{0, 0}
    (rootsModularCoefficient.{0, 0} k Ω ell) n 1

/-- The literal original pairing on the actual carried targets. -/
private def retainedOriginalNormResidueBundledPairing
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell n : ℕ) :=
  retainedNativeModularPairingOn (m := ell)
    (G := InfiniteGalois.profiniteGalGrp k Ω)
    (A := retainedOriginalNormResidueNativePowerTarget k Ω ell n)
    (B := retainedOriginalNormResidueNativeLastTarget k Ω ell)
    (Z := retainedOriginalNormResidueNativePowerTarget k Ω ell (n + 1))
    (P := retainedOriginalNormResidueNativePowerCoefficient k Ω ell n)
    (Q := retainedOriginalNormResidueNativePowerCoefficient k Ω ell 1)
    (T := retainedOriginalNormResidueNativePowerCoefficient k Ω ell (n + 1))
    (retainedOriginalNormResidueNativePowerTarget_eq k Ω ell n)
    (retainedOriginalNormResidueNativeLastTarget_eq k Ω ell)
    (retainedOriginalNormResidueNativePowerTarget_eq k Ω ell (n + 1))
    (retainedOriginalNormResidueNativePowerMultiply k Ω ell n)

/-- Tensoring the two literal original arrows in the explicitly native category. -/
private def retainedOriginalNormResidueBundledTensorMap
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell n : ℕ) :=
  discreteTensorCoefficientMap.{0, 0, 0}
    (G := InfiniteGalois.profiniteGalGrp k Ω)
    (A' := retainedOriginalNormResidueNativePowerTarget k Ω ell n)
    (B' := retainedOriginalNormResidueNativeLastTarget k Ω ell)
    (retainedRootsTensorPowerTopRepIso k Ω ell n).hom
    (retainedOriginalNormResidueLastBundledArrow k Ω ell)

/-- The actual carried-target pairing condition follows from the all-vector law. -/
private theorem retainedOriginalNormResidueBundledPairing_coefficient
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] (ell n : ℕ)
    (w : rootsOfUnityZModRepTensorPowerTopRep (K := k) (L := Ω) ell (n + 1)) :
    (retainedRootsTensorPowerTopRepIso k Ω ell (n + 1)).hom.hom w =
      (retainedOriginalNormResidueBundledPairing k Ω ell n).hom
        ((retainedOriginalNormResidueBundledTensorMap k Ω ell n).hom
          ((retainedRootsTensorSuccTopRepIso k Ω ell n).hom.hom w)) := by
  change (retainedRootsTensorPowerTopRepIso k Ω ell (n + 1)).hom.hom w =
    ModularDiscreteAction.homToAdd
      (ModularDiscreteAction.modularPowerMultiply.{0, 0}
        (rootsModularCoefficient.{0, 0} k Ω ell) n 1)
      ((ModularDiscreteAction.modularNativeTensorCoordinatesIso.{0, 0}
        (rootsModularTensorPower.{0, 0} k Ω ell n)
        (rootsModularTensorPower.{0, 0} k Ω ell 1)).inv.hom
        ((discreteTensorCoefficientMap.{0, 0, 0}
          (G := InfiniteGalois.profiniteGalGrp k Ω)
          (retainedRootsTensorPowerTopRepIso k Ω ell n).hom
          ((rootsOfUnityZModRepTensorPowerTopRepOneIso (K := k) (L := Ω) ell).inv ≫
            (retainedRootsTensorPowerTopRepIso k Ω ell 1).hom)).hom w))
  exact retainedOriginalNormResidueSuccessorCoefficient_value k Ω ell n w

/-- A native pairing on the tensor cup is the existing modular coefficient cup. -/
private theorem retainedNativeModularPairing_cup
    {m : ℕ} {G : ProfiniteGrp}
    {P Q T : ModularDiscreteAction.Coefficient.{0, 0} m G}
    (μ : ModularDiscreteAction.tensorObj.{0, 0} P Q ⟶ T) (p q : ℕ)
    (x : continuousCohomology.{0, 0, 0} p (ModularDiscreteAction.toTopRep.{0, 0}.obj P))
    (y : continuousCohomology.{0, 0, 0} q (ModularDiscreteAction.toTopRep.{0, 0}.obj Q)) :
    ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := G)
      (X := discreteTensorCoefficient.{0, 0, 0}
        (ModularDiscreteAction.toTopRep.{0, 0}.obj P)
        (ModularDiscreteAction.toTopRep.{0, 0}.obj Q))
      (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj T)
      (ContinuousMonoidHom.id G) (retainedNativeModularPairing μ) (p + q)
      (discreteContinuousCup.{0, 0, 0}
        (ModularDiscreteAction.toTopRep.{0, 0}.obj P)
        (ModularDiscreteAction.toTopRep.{0, 0}.obj Q) p q x y) =
      ModularDiscreteAction.modularCoefficientNativeCup.{0, 0} μ p q x y := by
  let W := discreteTensorCoefficient.{0, 0, 0}
    (ModularDiscreteAction.toTopRep.{0, 0}.obj P)
    (ModularDiscreteAction.toTopRep.{0, 0}.obj Q)
  let c := discreteContinuousCup.{0, 0, 0}
    (ModularDiscreteAction.toTopRep.{0, 0}.obj P)
    (ModularDiscreteAction.toTopRep.{0, 0}.obj Q) p q x y
  have h := congrArg (fun f => f.hom c)
    (ContinuousCohomology.map_comp.{0, 0, 0} (k := ZMod m)
      (G := G) (H := G) (K := G) (X := W)
      (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj
        (ModularDiscreteAction.tensorObj.{0, 0} P Q))
      (Z := ModularDiscreteAction.toTopRep.{0, 0}.obj T)
      (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G)
      (ModularDiscreteAction.modularNativeTensorCoordinatesIso.{0, 0} P Q).inv
      (ModularDiscreteAction.toTopRep.{0, 0}.map μ) (p + q))
  exact h

universe retainedProjectionR retainedProjectionV
/-- Abstract topological-module morphism application agrees with its stored function projection. -/
private theorem topModule_hom_apply_eq_toFun {R : Type retainedProjectionR} [Ring R] [TopologicalSpace R]
    {X Y : TopModuleCat.{retainedProjectionV} R} (f : X ⟶ Y) (x : X) :
    (ConcreteCategory.hom f) x = (TopModuleCat.Hom.hom f).toFun x := rfl

/-- An abstract category morphism has its same stored function when coerced directly. -/
private theorem topModule_coe_apply_eq_toFun {R : Type retainedProjectionR} [Ring R] [TopologicalSpace R]
    {X Y : TopModuleCat.{retainedProjectionV} R} (f : X ⟶ Y) (x : X) :
    f x = (TopModuleCat.Hom.hom f).toFun x := rfl

/-- The canonical coefficient cup factor already composes to the original modular cup. -/
private theorem retainedDiscreteCup_modularFactor
    {m : ℕ} {G : ProfiniteGrp}
    {A B W : TopRep.{0, 0, 0} (ZMod m) G}
    [DiscreteTopology A] [DiscreteTopology B]
    {P Q T : ModularDiscreteAction.Coefficient.{0, 0} m G}
    (s : W ≅ discreteTensorCoefficient.{0, 0, 0} A B)
    (f : W ⟶ ModularDiscreteAction.toTopRep.{0, 0}.obj T)
    (fx : A ⟶ ModularDiscreteAction.toTopRep.{0, 0}.obj P)
    (fy : B ⟶ ModularDiscreteAction.toTopRep.{0, 0}.obj Q)
    (μ : ModularDiscreteAction.tensorObj.{0, 0} P Q ⟶ T)
    (hf : ∀ w : W, f.hom w =
      (retainedNativeModularPairing μ).hom
        ((discreteTensorCoefficientMap.{0, 0, 0} (G := G) fx fy).hom (s.hom.hom w)))
    (p q : ℕ) (x : continuousCohomology.{0, 0, 0} p A)
    (y : continuousCohomology.{0, 0, 0} q B) :
    ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := G)
      (X := W) (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj T)
      (ContinuousMonoidHom.id G) f (p + q)
      (ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := G)
        (X := discreteTensorCoefficient.{0, 0, 0} A B) (Y := W)
        (ContinuousMonoidHom.id G) s.inv (p + q)
        (discreteContinuousCup.{0, 0, 0} A B p q x y)) =
    ModularDiscreteAction.modularCoefficientNativeCup.{0, 0} μ p q
      (ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := G)
        (X := A) (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj P)
        (ContinuousMonoidHom.id G) fx p x)
      (ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := G)
        (X := B) (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj Q)
        (ContinuousMonoidHom.id G) fy q y) := by
  have h := retainedDiscreteCup_factor s f fx fy (retainedNativeModularPairing μ)
    hf p q x y
  exact h.trans (retainedNativeModularPairing_cup μ p q _ _)

/-- The existing generic modular cup factor has its literal stored function endpoints. -/
private theorem retainedDiscreteCup_modularFactor_toFun
    {m : ℕ} {G : ProfiniteGrp}
    {A B W : TopRep.{0, 0, 0} (ZMod m) G}
    [DiscreteTopology A] [DiscreteTopology B]
    {P Q T : ModularDiscreteAction.Coefficient.{0, 0} m G}
    (s : W ≅ discreteTensorCoefficient.{0, 0, 0} A B)
    (f : W ⟶ ModularDiscreteAction.toTopRep.{0, 0}.obj T)
    (fx : A ⟶ ModularDiscreteAction.toTopRep.{0, 0}.obj P)
    (fy : B ⟶ ModularDiscreteAction.toTopRep.{0, 0}.obj Q)
    (μ : ModularDiscreteAction.tensorObj.{0, 0} P Q ⟶ T)
    (hf : ∀ w : W, f.hom w =
      (retainedNativeModularPairing μ).hom
        ((discreteTensorCoefficientMap.{0, 0, 0} (G := G) fx fy).hom (s.hom.hom w)))
    (p q : ℕ) (x : continuousCohomology.{0, 0, 0} p A)
    (y : continuousCohomology.{0, 0, 0} q B) :
    (TopModuleCat.Hom.hom
      (ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := G)
        (X := W) (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj T)
        (ContinuousMonoidHom.id G) f (p + q))).toFun
      ((TopModuleCat.Hom.hom
        (ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := G)
          (X := discreteTensorCoefficient.{0, 0, 0} A B) (Y := W)
          (ContinuousMonoidHom.id G) s.inv (p + q))).toFun
        (discreteContinuousCup.{0, 0, 0} A B p q x y)) =
    ModularDiscreteAction.modularCoefficientNativeCup.{0, 0} μ p q
      ((TopModuleCat.Hom.hom
        (ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := G)
          (X := A) (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj P)
          (ContinuousMonoidHom.id G) fx p)).toFun x)
      ((TopModuleCat.Hom.hom
        (ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := G)
          (X := B) (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj Q)
          (ContinuousMonoidHom.id G) fy q)).toFun y) := by
  simpa only [topModule_hom_apply_eq_toFun] using
    (retainedDiscreteCup_modularFactor (m := m) (G := G)
      (A := A) (B := B) (W := W) (P := P) (Q := Q) (T := T)
      s f fx fy μ hf p q x y)

/-- A proved original coefficient condition cancels the genuine unitor before H. -/
private theorem retainedOneIso_map
    {R : Type} [CommRing R] [TopologicalSpace R]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z : TopRep.{0, 0, 0} R G} (o : X ≅ Y) (e : X ⟶ Z) (fy : Y ⟶ Z)
    (hf : ∀ y : Y, fy.hom y = e.hom (o.inv.hom y))
    (degree : ℕ) (x : continuousCohomology.{0, 0, 0} degree X) :
    ContinuousCohomology.map.{0, 0, 0} (k := R) (G := G) (H := G)
      (X := Y) (Y := Z) (ContinuousMonoidHom.id G) fy degree
      (ContinuousCohomology.map.{0, 0, 0} (k := R) (G := G) (H := G)
        (X := X) (Y := Y) (ContinuousMonoidHom.id G) o.hom degree x) =
    ContinuousCohomology.map.{0, 0, 0} (k := R) (G := G) (H := G)
      (X := X) (Y := Z) (ContinuousMonoidHom.id G) e degree x := by
  have hm := congrArg (fun v => v.hom x)
    (ContinuousCohomology.map_comp.{0, 0, 0} (k := R)
      (G := G) (H := G) (K := G) (X := X) (Y := Y) (Z := Z)
      (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) o.hom fy degree)
  have hcoef : o.hom ≫ fy = e := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro z
    have h := hf (o.hom.hom z)
    have hz : o.inv.hom (o.hom.hom z) = z :=
      congrArg (fun u => u.hom z) o.hom_inv_id
    exact h.trans (congrArg e.hom hz)
  have hc := congrArg
    (fun u : X ⟶ Z => ContinuousCohomology.map.{0, 0, 0} (k := R)
      (G := G) (H := G) (X := X) (Y := Z) (ContinuousMonoidHom.id G) u degree x) hcoef
  exact hm.symm.trans hc

/-- The existing generic unitor square has its literal stored function endpoints. -/
private theorem retainedOneIso_map_toFun
    {R : Type} [CommRing R] [TopologicalSpace R]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z : TopRep.{0, 0, 0} R G} (o : X ≅ Y) (e : X ⟶ Z) (fy : Y ⟶ Z)
    (hf : ∀ y : Y, fy.hom y = e.hom (o.inv.hom y))
    (degree : ℕ) (x : continuousCohomology.{0, 0, 0} degree X) :
    (TopModuleCat.Hom.hom
      (ContinuousCohomology.map.{0, 0, 0} (k := R) (G := G) (H := G)
        (X := Y) (Y := Z) (ContinuousMonoidHom.id G) fy degree)).toFun
      ((TopModuleCat.Hom.hom
        (ContinuousCohomology.map.{0, 0, 0} (k := R) (G := G) (H := G)
          (X := X) (Y := Y) (ContinuousMonoidHom.id G) o.hom degree)).toFun x) =
    (TopModuleCat.Hom.hom
      (ContinuousCohomology.map.{0, 0, 0} (k := R) (G := G) (H := G)
        (X := X) (Y := Z) (ContinuousMonoidHom.id G) e degree)).toFun x := by
  simpa only [topModule_hom_apply_eq_toFun] using
    (retainedOneIso_map (R := R) (G := G) (X := X) (Y := Y) (Z := Z)
      o e fy hf degree x)

private local instance retainedFiniteCupSourceDiscrete {m : ℕ} {G : ProfiniteGrp}
    (A : Rep (ZMod m) G) : DiscreteTopology A.discreteTopRep := ⟨rfl⟩

/-- A genuine finite tensor cup inflates through a proved coefficient factor. -/
private theorem retainedFiniteCup_factor
    {m : ℕ} {G H : ProfiniteGrp} [DiscreteTopology G]
    (A B : Rep (ZMod m) G) (A' B' W : TopRep.{0, 0, 0} (ZMod m) H)
    [DiscreteTopology A'] [DiscreteTopology B']
    (φ : H →ₜ* G) (s : W ≅ discreteTensorCoefficient.{0, 0, 0} A' B')
    (i : TopRep.res φ.toMonoidHom (A ⊗ B).discreteTopRep ⟶ W)
    (f : TopRep.res φ.toMonoidHom A.discreteTopRep ⟶ A')
    (g : TopRep.res φ.toMonoidHom B.discreteTopRep ⟶ B')
    (hi : ∀ t : TopRep.res φ.toMonoidHom (A ⊗ B).discreteTopRep, i.hom t =
      (((TopRep.resFunctor φ.toMonoidHom).map
        (groupCohomology.retainedFiniteTensorTopRepIso m G A B).hom) ≫
        (discreteTensorGroupCoefficientHom.{0, 0, 0, 0}
          (G := G) (H := H) φ f g ≫ s.inv)).hom t)
    (p q : ℕ) (a : groupCohomology A p) (b : groupCohomology B q) :
    ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := H)
      (X := (A ⊗ B).discreteTopRep) (Y := W) φ i (p + q)
      (groupCohomology.finiteDiscreteCohomologyLinearEquiv (A ⊗ B) (p + q)
        ((groupCohomology.cup G (ZMod m) A B p q).hom (a ⊗ₜ[ZMod m] b))) =
    ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := H) (H := H)
      (X := discreteTensorCoefficient.{0, 0, 0} A' B') (Y := W)
      (ContinuousMonoidHom.id H) s.inv (p + q)
      (discreteContinuousCup.{0, 0, 0} A' B' p q
        (ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := H)
          (X := A.discreteTopRep) (Y := A') φ f p
          (groupCohomology.finiteDiscreteCohomologyLinearEquiv A p a))
        (ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := H)
          (X := B.discreteTopRep) (Y := B') φ g q
          (groupCohomology.finiteDiscreteCohomologyLinearEquiv B q b))) := by
  let e := (groupCohomology.retainedFiniteTensorTopRepIso m G A B).hom
  let t := discreteTensorGroupCoefficientHom.{0, 0, 0, 0}
    (G := G) (H := H) φ f g
  let z := groupCohomology.finiteDiscreteCohomologyLinearEquiv (A ⊗ B) (p + q)
    ((groupCohomology.cup G (ZMod m) A B p q).hom (a ⊗ₜ[ZMod m] b))
  have hcoef : i = (TopRep.resFunctor φ.toMonoidHom).map e ≫ (t ≫ s.inv) := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    exact hi
  have h1 := congrArg (fun v => v.hom z)
    (ContinuousCohomology.map_comp.{0, 0, 0} (k := ZMod m)
      (G := G) (H := G) (K := H)
      (X := (A ⊗ B).discreteTopRep)
      (Y := discreteTensorCoefficient.{0, 0, 0} A.discreteTopRep B.discreteTopRep)
      (Z := W) (ContinuousMonoidHom.id G) φ e (t ≫ s.inv) (p + q))
  let v := ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := G)
    (X := (A ⊗ B).discreteTopRep)
    (Y := discreteTensorCoefficient.{0, 0, 0} A.discreteTopRep B.discreteTopRep)
    (ContinuousMonoidHom.id G) e (p + q) z
  have h2 := congrArg (fun u => u.hom v)
    (ContinuousCohomology.map_comp.{0, 0, 0} (k := ZMod m)
      (G := G) (H := H) (K := H)
      (X := discreteTensorCoefficient.{0, 0, 0} A.discreteTopRep B.discreteTopRep)
      (Y := discreteTensorCoefficient.{0, 0, 0} A' B') (Z := W)
      φ (ContinuousMonoidHom.id H) t s.inv (p + q))
  have h0 := congrArg
    (fun u => ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := G) (H := H)
      (X := (A ⊗ B).discreteTopRep) (Y := W) φ u (p + q) z) hcoef
  have hc := groupCohomology.retainedFiniteCup_inflation m G H A B A' B' φ f g p q a b
  exact h0.trans (h1.trans (h2.trans
    (congrArg (ContinuousCohomology.map.{0, 0, 0} (k := ZMod m) (G := H) (H := H)
      (X := discreteTensorCoefficient.{0, 0, 0} A' B') (Y := W)
      (ContinuousMonoidHom.id H) s.inv (p + q)) hc)))

end GaloisUnits

namespace MilnorK
attribute [local instance] GaloisUnits.retainedFiniteCupSourceDiscrete

open scoped TensorProduct


private local instance retainedPositiveFiniteGalois (F : Type) [Field F] : IsGalois F (SeparableClosure F) :=
  IsSepClosure.isGalois

private local instance retainedPositiveFinitePowerDiscrete (F : Type) [Field F] (ell n : ℕ) :
    DiscreteTopology
      (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell n) := ⟨rfl⟩
private local instance retainedPositiveFiniteRootDiscrete (F : Type) [Field F] (ell : ℕ) :
    DiscreteTopology (rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell) := ⟨rfl⟩

/-- The existing tensor inflation factor in its actual bundled source and target categories. -/
private def retainedOriginalFiniteSuccessorTensorArrow (F : Type) [Field F] (ell : ℕ)
    (L : FiniteGaloisKummerLayer F) (n : ℕ) :=
  let G := InfiniteGalois.profiniteGalGrp F L
  let H := InfiniteGalois.profiniteGalGrp F (SeparableClosure F)
  let A : Rep (ZMod ell) G :=
    rootsOfUnityZModRepTensorPower (K := F) (L := L) ell (n + 1)
  let B : Rep (ZMod ell) G := rootsOfUnityZModRep (K := F) (L := L) ell
  let A' : TopRep.{0, 0, 0} (ZMod ell) H :=
    rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1)
  let B' : TopRep.{0, 0, 0} (ZMod ell) H :=
    rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell
  let φ : H →ₜ* G := finiteGaloisKummerLayerRestrictionContinuous F L
  let f : TopRep.res φ.toMonoidHom A.discreteTopRep ⟶ A' :=
    finiteGaloisKummerLayerTensorPowerTopRepTransition F ell L n
  let g : TopRep.res φ.toMonoidHom B.discreteTopRep ⟶ B' :=
    finiteGaloisKummerLayerRootsTopRepTransition F ell L
  let e := (groupCohomology.retainedFiniteTensorTopRepIso ell G A B).hom
  let t := discreteTensorGroupCoefficientHom.{0, 0, 0, 0}
    (G := G) (H := H) φ f g
  let s := GaloisUnits.retainedRootsTensorSuccTopRepIso F (SeparableClosure F) ell (n + 1)
  (TopRep.resFunctor φ.toMonoidHom).map e ≫
    GaloisUnits.retainedCompFromRight (C := TopRep.{0, 0, 0} (ZMod ell) H) s.inv t

/-- This tensor factor keeps the literal original prefix and last-root values. -/
private theorem retainedOriginalFiniteSuccessorTensorArrow_tmul (F : Type) [Field F] (ell : ℕ)
    (L : FiniteGaloisKummerLayer F) (n : ℕ)
    (x : rootsOfUnityZModRepTensorPower (K := F) (L := L) ell (n + 1))
    (a : rootsOfUnityZModRep (K := F) (L := L) ell) :
    (retainedOriginalFiniteSuccessorTensorArrow F ell L n).hom (x ⊗ₜ[ZMod ell] a) =
      (finiteGaloisKummerLayerTensorPowerTopRepTransition F ell L n).hom x ⊗ₜ[ZMod ell]
        (finiteGaloisKummerLayerRootsTopRepTransition F ell L).hom a := by
  let G := InfiniteGalois.profiniteGalGrp F L
  let H := InfiniteGalois.profiniteGalGrp F (SeparableClosure F)
  let A : Rep (ZMod ell) G :=
    rootsOfUnityZModRepTensorPower (K := F) (L := L) ell (n + 1)
  let B : Rep (ZMod ell) G := rootsOfUnityZModRep (K := F) (L := L) ell
  let A' : TopRep.{0, 0, 0} (ZMod ell) H :=
    rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1)
  let B' : TopRep.{0, 0, 0} (ZMod ell) H :=
    rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell
  let φ : H →ₜ* G := finiteGaloisKummerLayerRestrictionContinuous F L
  let f : TopRep.res φ.toMonoidHom A.discreteTopRep ⟶ A' :=
    finiteGaloisKummerLayerTensorPowerTopRepTransition F ell L n
  let g : TopRep.res φ.toMonoidHom B.discreteTopRep ⟶ B' :=
    finiteGaloisKummerLayerRootsTopRepTransition F ell L
  change (discreteTensorGroupCoefficientHom.{0, 0, 0, 0}
      (G := G) (H := H) (A := A.discreteTopRep) (B := B.discreteTopRep)
      (A' := A') (B' := B') φ f g).hom (x ⊗ₜ[ZMod ell] a) =
    f.hom x ⊗ₜ[ZMod ell] g.hom a
  exact discreteTensorGroupCoefficientHom_tmul.{0, 0, 0, 0}
    (G := G) (H := H) φ f g x a

/-- Every balanced tensor vector has the actual original successor inflation coefficient. -/
private theorem retainedOriginalFiniteSuccessorCoefficient (F : Type) [Field F] (ell : ℕ)
    (L : FiniteGaloisKummerLayer F) (n : ℕ)
    (w : rootsOfUnityZModRepTensorPower (K := F) (L := L) ell ((n + 1) + 1)) :
    (finiteGaloisKummerLayerTensorPowerTopRepTransition F ell L (n + 1)).hom w =
      (retainedOriginalFiniteSuccessorTensorArrow F ell L n).hom w := by
  let l := (finiteGaloisKummerLayerTensorPowerTopRepTransition F ell L (n + 1)).hom.toContinuousLinearMap.toLinearMap
  let r := (retainedOriginalFiniteSuccessorTensorArrow F ell L n).hom.toContinuousLinearMap.toLinearMap
  change l w = r w
  have h : l = r := TensorProduct.ext' fun x a =>
    (retainedFiniteTensorPowerInflation_succ_tmul F ell L n x a).trans
      (retainedOriginalFiniteSuccessorTensorArrow_tmul F ell L n x a).symm
  exact congrArg (fun f => f w) h

private local instance retainedPositiveFiniteLayerDiscrete (F : Type) [Field F] (L : FiniteGaloisKummerLayer F) :
    DiscreteTopology (InfiniteGalois.profiniteGalGrp F L) := by
  let _ : Finite (InfiniteGalois.profiniteGalGrp F L) := by
    change Finite (L ≃ₐ[F] L)
    infer_instance
  infer_instance

/-- The actual finite successor cup square, with its proved coefficient condition. -/
private theorem retainedOriginalFiniteSuccessorCup (F : Type) [Field F] (ell : ℕ)
    (L : FiniteGaloisKummerLayer F) (n : ℕ) :
    type_of% (
  GaloisUnits.retainedFiniteCup_factor (m := ell)
    (G := InfiniteGalois.profiniteGalGrp F L)
    (H := InfiniteGalois.profiniteGalGrp F (SeparableClosure F))
    (rootsOfUnityZModRepTensorPower (K := F) (L := L) ell (n + 1))
    (rootsOfUnityZModRep (K := F) (L := L) ell)
    (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1))
    (rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)
    (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell ((n + 1) + 1))
    (finiteGaloisKummerLayerRestrictionContinuous F L)
    (GaloisUnits.retainedRootsTensorSuccTopRepIso F (SeparableClosure F) ell (n + 1))
    (finiteGaloisKummerLayerTensorPowerTopRepTransition F ell L (n + 1))
    (finiteGaloisKummerLayerTensorPowerTopRepTransition F ell L n)
    (finiteGaloisKummerLayerRootsTopRepTransition F ell L)
    (retainedOriginalFiniteSuccessorCoefficient F ell L n) (n + 1) 1 ) :=
  GaloisUnits.retainedFiniteCup_factor (m := ell)
    (G := InfiniteGalois.profiniteGalGrp F L)
    (H := InfiniteGalois.profiniteGalGrp F (SeparableClosure F))
    (rootsOfUnityZModRepTensorPower (K := F) (L := L) ell (n + 1))
    (rootsOfUnityZModRep (K := F) (L := L) ell)
    (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1))
    (rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)
    (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell ((n + 1) + 1))
    (finiteGaloisKummerLayerRestrictionContinuous F L)
    (GaloisUnits.retainedRootsTensorSuccTopRepIso F (SeparableClosure F) ell (n + 1))
    (finiteGaloisKummerLayerTensorPowerTopRepTransition F ell L (n + 1))
    (finiteGaloisKummerLayerTensorPowerTopRepTransition F ell L n)
    (finiteGaloisKummerLayerRootsTopRepTransition F ell L)
    (retainedOriginalFiniteSuccessorCoefficient F ell L n) (n + 1) 1

/-- The actual cohomology map of oldOne.inv followed by the original En_1. -/
private def retainedOriginalRootOneCohomologyMap (F : Type) [Field F] (ell degree : ℕ) :=
  ContinuousCohomology.map.{0, 0, 0} (k := ZMod ell)
    (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
    (H := SeparableClosure F ≃ₐ[F] SeparableClosure F)
    (X := rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)
    (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj
      (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1))
    (ContinuousMonoidHom.id (SeparableClosure F ≃ₐ[F] SeparableClosure F))
    (GaloisUnits.retainedOriginalNormResidueLastBundledArrow F (SeparableClosure F) ell) degree

/-- The genuine old one normalization preserves the literal original H comparison. -/
private theorem retainedOriginalRootOneUnitorComparison (F : Type) [Field F] (ell degree : ℕ) :
    type_of% (
  GaloisUnits.retainedOneIso_map_toFun (R := ZMod ell)
    (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
    (X := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell 1)
    (Y := rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)
    (Z := ModularDiscreteAction.toTopRep.{0, 0}.obj
      (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1))
    (rootsOfUnityZModRepTensorPowerTopRepOneIso (K := F) (L := SeparableClosure F) ell)
    (GaloisUnits.retainedRootsTensorPowerTopRepIso F (SeparableClosure F) ell 1).hom
    (GaloisUnits.retainedOriginalNormResidueLastBundledArrow F (SeparableClosure F) ell)
    (fun y => GaloisUnits.retainedOriginalNormResidueLastBundledArrow_value F (SeparableClosure F) ell y)
    degree ) :=
  GaloisUnits.retainedOneIso_map_toFun (R := ZMod ell)
    (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
    (X := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell 1)
    (Y := rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)
    (Z := ModularDiscreteAction.toTopRep.{0, 0}.obj
      (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1))
    (rootsOfUnityZModRepTensorPowerTopRepOneIso (K := F) (L := SeparableClosure F) ell)
    (GaloisUnits.retainedRootsTensorPowerTopRepIso F (SeparableClosure F) ell 1).hom
    (GaloisUnits.retainedOriginalNormResidueLastBundledArrow F (SeparableClosure F) ell)
    (fun y => GaloisUnits.retainedOriginalNormResidueLastBundledArrow_value F (SeparableClosure F) ell y)
    degree

/-- The literal existing finite one class, stored with its original cohomology source. -/
private def retainedOriginalFiniteOneClass (F : Type) [Field F] (ell : ℕ) (L : FiniteGaloisKummerLayer F)
    (a : Fˣ) (d : Lˣ) (hpow : (d : L) ^ ell = algebraMap F L (a : F)) :=
  finiteGaloisKummerLayerIteratedCupToContinuous F ell L 0
    (kernelKummerIteratedCupClassZMod F L ell 0
      (fun _ : Fin 1 => (a : F)) (fun _ : Fin 1 => d) (fun _ : Fin 1 => hpow))

/-- A genuine unitor relation transports unmapped normalization to the independently known symbol. -/
private theorem retainedOneFunction_normalization_to_symbol {I J S : Type*}
    (ho : I → J) (hy : J → S) (he : I → S) (i : I) (j : J) (s : S)
    (hu : ∀ x, hy (ho x) = he x) (hn : ho i = j) (hs : he i = s) : hy j = s :=
  (congrArg hy hn).symm.trans ((hu i).trans hs)
/-- The actual inflated finite H1 root-class. -/
private def retainedOriginalInflatedRootH1 (F : Type) [Field F] (ell : ℕ) (L : FiniteGaloisKummerLayer F)
    (a : Fˣ) (d : Lˣ) (hpow : (d : L) ^ ell = algebraMap F L (a : F)) :=
  ContinuousCohomology.map.{0, 0, 0}
    (finiteGaloisKummerLayerRestrictionContinuous F L)
    (finiteGaloisKummerLayerRootsTopRepTransition F ell L) 1
    (groupCohomology.finiteDiscreteCohomologyLinearEquiv
      (rootsOfUnityZModRep (K := F) (L := L) ell) 1
      (kernelKummerH1ClassZMod F L ell (a : F) d hpow))

/-- The actual unmapped Field one-class normalization in its literal function projection. -/
private theorem retainedOriginalFieldOneUnmappedNormalization
    (F : Type) [Field F] (ell : ℕ) (L : FiniteGaloisKummerLayer F)
    (a : Fˣ) (d : Lˣ) (hpow : (d : L) ^ ell = algebraMap F L (a : F)) :
    (TopModuleCat.Hom.hom
      (ContinuousCohomology.map.{0, 0, 0} (k := ZMod ell)
        (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
        (H := SeparableClosure F ≃ₐ[F] SeparableClosure F)
        (X := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell 1)
        (Y := rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)
        (ContinuousMonoidHom.id (SeparableClosure F ≃ₐ[F] SeparableClosure F))
        (rootsOfUnityZModRepTensorPowerTopRepOneIso (K := F) (L := SeparableClosure F) ell).hom 1)).toFun
      (retainedOriginalFiniteOneClass F ell L a d hpow) = retainedOriginalInflatedRootH1 F ell L a d hpow := by
  have hn := retainedFiniteKummerOne_normalize F ell L
    (fun _ : Fin 1 => a) (fun _ : Fin 1 => d) (fun _ : Fin 1 => hpow)
  simpa only [retainedOriginalFiniteOneClass, retainedOriginalInflatedRootH1,
    GaloisUnits.topModule_hom_apply_eq_toFun] using hn

/-- The genuine Field native one-symbol fact at the exact original one-weight map. -/
private theorem retainedOriginalFieldOneNativeSymbol (F : Type) [Field F] (ell : ℕ) (hell : IsUnit (ell : F))
    (L : FiniteGaloisKummerLayer F) (a : Fˣ) (d : Lˣ)
    (hpow : (d : L) ^ ell = algebraMap F L (a : F)) :
    (TopModuleCat.Hom.hom
      (ContinuousCohomology.map.{0, 0, 0} (k := ZMod ell)
        (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
        (H := SeparableClosure F ≃ₐ[F] SeparableClosure F)
        (X := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell 1)
        (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj
          (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1))
        (ContinuousMonoidHom.id (SeparableClosure F ≃ₐ[F] SeparableClosure F))
        (GaloisUnits.retainedRootsTensorPowerTopRepIso F (SeparableClosure F) ell 1).hom 1)).toFun
      (retainedOriginalFiniteOneClass F ell L a d hpow) =
    OriginalNative.tensorSymbol F (SeparableClosure F) ell hell 1
      (fun _ : Fin 1 => Additive.ofMul a) := by
  let i := retainedOriginalFiniteOneClass F ell L a d hpow
  let s := OriginalNative.tensorSymbol F (SeparableClosure F) ell hell 1
    (fun _ : Fin 1 => Additive.ofMul a)
  have hs := retainedFiniteOne_normResidue F ell hell L
    (fun _ : Fin 1 => a) (fun _ : Fin 1 => d) (fun _ : Fin 1 => hpow)
  have hexact : (TopModuleCat.Hom.hom
      (retainedOriginalNormResidueCohomologyMap F ell 1 1)).toFun i = s :=
    (GaloisUnits.topModule_hom_apply_eq_toFun
      (retainedOriginalNormResidueCohomologyMap F ell 1 1) i).symm.trans hs
  dsimp only [retainedOriginalNormResidueCohomologyMap, i, s] at hexact ⊢
  generalize ha : (TopModuleCat.Hom.hom
    (ContinuousCohomology.map.{0, 0, 0} (k := ZMod ell)
      (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
      (H := SeparableClosure F ≃ₐ[F] SeparableClosure F)
      (X := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell 1)
      (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj
        (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1))
      (ContinuousMonoidHom.id (SeparableClosure F ≃ₐ[F] SeparableClosure F))
      (GaloisUnits.retainedRootsTensorPowerTopRepIso F (SeparableClosure F) ell 1).hom 1)).toFun
      (retainedOriginalFiniteOneClass F ell L a d hpow) = aa at hexact ⊢
  generalize hb : OriginalNative.tensorSymbol F (SeparableClosure F) ell hell 1
    (fun _ : Fin 1 => Additive.ofMul a) = bb at hexact ⊢
  clear ha hb
  dsimp only [OriginalNative.normResidueCohomology, rootsModularNativeCohomology,
    ModularDiscreteAction.toTopRep, Functor.comp_obj] at aa bb hexact ⊢
  exact hexact

/-- The unchanged actual Field unitor fact, with the literal old RootMap getter retained. -/
private theorem retainedOriginalFieldOneUnitor (F : Type) [Field F] (ell : ℕ)
    (x : continuousCohomology.{0, 0, 0} 1
      (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell 1)) :
    (TopModuleCat.Hom.hom (retainedOriginalRootOneCohomologyMap F ell 1)).toFun
      ((TopModuleCat.Hom.hom
        (ContinuousCohomology.map.{0, 0, 0} (k := ZMod ell)
          (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
          (H := SeparableClosure F ≃ₐ[F] SeparableClosure F)
          (X := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell 1)
          (Y := rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)
          (ContinuousMonoidHom.id (SeparableClosure F ≃ₐ[F] SeparableClosure F))
          (rootsOfUnityZModRepTensorPowerTopRepOneIso (K := F) (L := SeparableClosure F) ell).hom 1)).toFun x) =
    (TopModuleCat.Hom.hom
      (ContinuousCohomology.map.{0, 0, 0} (k := ZMod ell)
        (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
        (H := SeparableClosure F ≃ₐ[F] SeparableClosure F)
        (X := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell 1)
        (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj
          (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1))
        (ContinuousMonoidHom.id (SeparableClosure F ≃ₐ[F] SeparableClosure F))
        (GaloisUnits.retainedRootsTensorPowerTopRepIso F (SeparableClosure F) ell 1).hom 1)).toFun x := by
  have h := retainedOriginalRootOneUnitorComparison F ell 1 x
  dsimp only [retainedOriginalRootOneCohomologyMap] at ⊢
  generalize ha : (TopModuleCat.Hom.hom
    (ContinuousCohomology.map.{0, 0, 0} (k := ZMod ell)
      (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
      (H := SeparableClosure F ≃ₐ[F] SeparableClosure F)
      (X := rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)
      (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj
        (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1))
      (ContinuousMonoidHom.id (SeparableClosure F ≃ₐ[F] SeparableClosure F))
      (GaloisUnits.retainedOriginalNormResidueLastBundledArrow F (SeparableClosure F) ell) 1)).toFun
      ((TopModuleCat.Hom.hom
        (ContinuousCohomology.map.{0, 0, 0} (k := ZMod ell)
          (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
          (H := SeparableClosure F ≃ₐ[F] SeparableClosure F)
          (X := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell 1)
          (Y := rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)
          (ContinuousMonoidHom.id (SeparableClosure F ≃ₐ[F] SeparableClosure F))
          (rootsOfUnityZModRepTensorPowerTopRepOneIso (K := F) (L := SeparableClosure F) ell).hom
          1)).toFun x) = aa at h ⊢
  generalize hb : (TopModuleCat.Hom.hom
    (ContinuousCohomology.map.{0, 0, 0} (k := ZMod ell)
      (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
      (H := SeparableClosure F ≃ₐ[F] SeparableClosure F)
      (X := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell 1)
      (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj
        (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1))
      (ContinuousMonoidHom.id (SeparableClosure F ≃ₐ[F] SeparableClosure F))
      (GaloisUnits.retainedRootsTensorPowerTopRepIso F (SeparableClosure F) ell 1).hom 1)).toFun x = bb at h ⊢
  clear ha hb
  exact h

/-- The actual original Field RootMap sends the literal inflated H1 root-class to its original native symbol. -/
private theorem retainedOriginalFieldRootOneFunction_normResidue
    (F : Type) [Field F] (ell : ℕ) (hell : IsUnit (ell : F))
    (L : FiniteGaloisKummerLayer F) (a : Fˣ) (d : Lˣ)
    (hpow : (d : L) ^ ell = algebraMap F L (a : F)) :
    (TopModuleCat.Hom.hom (retainedOriginalRootOneCohomologyMap F ell 1)).toFun
        (retainedOriginalInflatedRootH1 F ell L a d hpow) =
      OriginalNative.tensorSymbol F (SeparableClosure F) ell hell 1
        (fun _ : Fin 1 => Additive.ofMul a) := by
  let ho := (TopModuleCat.Hom.hom
    (ContinuousCohomology.map.{0, 0, 0} (k := ZMod ell)
      (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
      (H := SeparableClosure F ≃ₐ[F] SeparableClosure F)
      (X := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell 1)
      (Y := rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)
      (ContinuousMonoidHom.id (SeparableClosure F ≃ₐ[F] SeparableClosure F))
      (rootsOfUnityZModRepTensorPowerTopRepOneIso (K := F) (L := SeparableClosure F) ell).hom 1)).toFun
  let hy := (TopModuleCat.Hom.hom (retainedOriginalRootOneCohomologyMap F ell 1)).toFun
  let he := (TopModuleCat.Hom.hom
    (ContinuousCohomology.map.{0, 0, 0} (k := ZMod ell)
      (G := SeparableClosure F ≃ₐ[F] SeparableClosure F)
      (H := SeparableClosure F ≃ₐ[F] SeparableClosure F)
      (X := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell 1)
      (Y := ModularDiscreteAction.toTopRep.{0, 0}.obj
        (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1))
      (ContinuousMonoidHom.id (SeparableClosure F ≃ₐ[F] SeparableClosure F))
      (GaloisUnits.retainedRootsTensorPowerTopRepIso F (SeparableClosure F) ell 1).hom 1)).toFun
  exact retainedOneFunction_normalization_to_symbol ho hy he
    (retainedOriginalFiniteOneClass F ell L a d hpow) (retainedOriginalInflatedRootH1 F ell L a d hpow)
    (OriginalNative.tensorSymbol F (SeparableClosure F) ell hell 1
      (fun _ : Fin 1 => Additive.ofMul a))
    (retainedOriginalFieldOneUnitor F ell)
    (retainedOriginalFieldOneUnmappedNormalization F ell L a d hpow)
    (retainedOriginalFieldOneNativeSymbol F ell hell L a d hpow)

/-- The same literal comparison uses the original category-morphism coercion. -/
private theorem retainedOriginalFieldRootOneFunction_normResidue_coe
    (F : Type) [Field F] (ell : ℕ) (hell : IsUnit (ell : F))
    (L : FiniteGaloisKummerLayer F) (a : Fˣ) (d : Lˣ)
    (hpow : (d : L) ^ ell = algebraMap F L (a : F)) :
    retainedOriginalRootOneCohomologyMap F ell 1 (retainedOriginalInflatedRootH1 F ell L a d hpow) =
      OriginalNative.tensorSymbol F (SeparableClosure F) ell hell 1
        (fun _ : Fin 1 => Additive.ofMul a) :=
  (GaloisUnits.topModule_coe_apply_eq_toFun _ _).trans
    (retainedOriginalFieldRootOneFunction_normResidue F ell hell L a d hpow)

/-- The actual inflated last-root H1 is the genuine original native one symbol. -/
private theorem retainedOriginalFiniteRootOne_normResidue (F : Type) [Field F] (ell : ℕ)
    (hell : IsUnit (ell : F)) (L : FiniteGaloisKummerLayer F)
    (a : Fˣ) (d : Lˣ) (hpow : (d : L) ^ ell = algebraMap F L (a : F)) :
    retainedOriginalRootOneCohomologyMap F ell 1
      (ContinuousCohomology.map.{0, 0, 0}
        (finiteGaloisKummerLayerRestrictionContinuous F L)
        (finiteGaloisKummerLayerRootsTopRepTransition F ell L) 1
        (groupCohomology.finiteDiscreteCohomologyLinearEquiv
          (rootsOfUnityZModRep (K := F) (L := L) ell) 1
          (kernelKummerH1ClassZMod F L ell (a : F) d hpow))) =
    OriginalNative.tensorSymbol F (SeparableClosure F) ell hell 1
      (fun _ : Fin 1 => Additive.ofMul a) :=
  retainedOriginalFieldRootOneFunction_normResidue_coe F ell hell L a d hpow

/-- The existing power map projected as a function with both endpoints stated. -/
private def retainedOriginalPowerCohomologyValue (F : Type) [Field F] (ell weight degree : ℕ)
    (x : continuousCohomology.{0, 0, 0} degree
      (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell weight)) :
    continuousCohomology.{0, 0, 0} degree
      (ModularDiscreteAction.toTopRep.{0, 0}.obj
        (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell weight)) :=
  (TopModuleCat.Hom.hom (retainedOriginalNormResidueCohomologyMap F ell weight degree)).toFun x

/-- The existing last-root arrow projected in its literal original target. -/
private def retainedOriginalRootCohomologyValue (F : Type) [Field F] (ell degree : ℕ)
    (y : continuousCohomology.{0, 0, 0} degree
      (rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)) :
    continuousCohomology.{0, 0, 0} degree
      (ModularDiscreteAction.toTopRep.{0, 0}.obj
        (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1)) :=
  (TopModuleCat.Hom.hom (retainedOriginalRootOneCohomologyMap F ell degree)).toFun y

/-- The original native cup has its three cohomology endpoints stated. -/
private def retainedOriginalNativeCupValue (F : Type) [Field F] (ell n : ℕ)
    (x : continuousCohomology.{0, 0, 0} (n + 1)
      (ModularDiscreteAction.toTopRep.{0, 0}.obj
        (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell (n + 1))))
    (y : continuousCohomology.{0, 0, 0} 1
      (ModularDiscreteAction.toTopRep.{0, 0}.obj
        (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1))) :
    continuousCohomology.{0, 0, 0} ((n + 1) + 1)
      (ModularDiscreteAction.toTopRep.{0, 0}.obj
        (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell ((n + 1) + 1))) :=
  rootsModularNativeCup.{0, 0} F (SeparableClosure F) ell (n + 1) 1 (n + 1) 1 x y

/-- The actual discrete cup at the original prefix and root source. -/
private def retainedOriginalTensorCupValue (F : Type) [Field F] (ell n : ℕ)
    (x : continuousCohomology.{0, 0, 0} (n + 1)
      (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1)))
    (y : continuousCohomology.{0, 0, 0} 1
      (rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)) :
    continuousCohomology.{0, 0, 0} ((n + 1) + 1)
      (discreteTensorCoefficient.{0, 0, 0} (R := ZMod ell)
        (G := InfiniteGalois.profiniteGalGrp F (SeparableClosure F))
        (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1))
        (rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)) :=
  discreteContinuousCup.{0, 0, 0} (R := ZMod ell)
    (G := InfiniteGalois.profiniteGalGrp F (SeparableClosure F))
    (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1))
    (rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell) (n + 1) 1 x y

/-- The actual inverse successor unitor has its source and target cohomology stated. -/
private def retainedOriginalSuccessorUnitorValue (F : Type) [Field F] (ell n : ℕ)
    (z : continuousCohomology.{0, 0, 0} ((n + 1) + 1)
      (discreteTensorCoefficient.{0, 0, 0} (R := ZMod ell)
        (G := InfiniteGalois.profiniteGalGrp F (SeparableClosure F))
        (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1))
        (rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell))) :
    continuousCohomology.{0, 0, 0} ((n + 1) + 1)
      (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell ((n + 1) + 1)) :=
  (TopModuleCat.Hom.hom
    (ContinuousCohomology.map.{0, 0, 0} (k := ZMod ell)
      (G := InfiniteGalois.profiniteGalGrp F (SeparableClosure F))
      (H := InfiniteGalois.profiniteGalGrp F (SeparableClosure F))
      (X := discreteTensorCoefficient.{0, 0, 0} (R := ZMod ell)
        (G := InfiniteGalois.profiniteGalGrp F (SeparableClosure F))
        (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1))
        (rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell))
      (Y := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell ((n + 1) + 1))
      (ContinuousMonoidHom.id (InfiniteGalois.profiniteGalGrp F (SeparableClosure F)))
      (GaloisUnits.retainedRootsTensorSuccTopRepIso F (SeparableClosure F) ell (n + 1)).inv
      ((n + 1) + 1))).toFun z

/-- The actual field factory instantiated at the literal original coefficients. -/
private theorem retainedOriginalFieldLiteralCupFactory (F : Type) [Field F] (ell n : ℕ) :
    type_of% (GaloisUnits.retainedDiscreteCup_modularFactor_toFun (m := ell)
    (G := InfiniteGalois.profiniteGalGrp F (SeparableClosure F))
    (A := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1))
    (B := rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)
    (W := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell ((n + 1) + 1))
    (P := rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell (n + 1))
    (Q := rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1)
    (T := rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell ((n + 1) + 1))
    (GaloisUnits.retainedRootsTensorSuccTopRepIso F (SeparableClosure F) ell (n + 1))
    (GaloisUnits.retainedRootsTensorPowerTopRepIso F (SeparableClosure F) ell ((n + 1) + 1)).hom
    (GaloisUnits.retainedRootsTensorPowerTopRepIso F (SeparableClosure F) ell (n + 1)).hom
    (GaloisUnits.retainedOriginalNormResidueLastBundledArrow F (SeparableClosure F) ell)
    (ModularDiscreteAction.modularPowerMultiply.{0, 0}
      (rootsModularCoefficient.{0, 0} F (SeparableClosure F) ell) (n + 1) 1)
    (GaloisUnits.retainedOriginalNormResidueBundledPairing_coefficient F (SeparableClosure F) ell (n + 1))
    (n + 1) 1) :=
  GaloisUnits.retainedDiscreteCup_modularFactor_toFun (m := ell)
    (G := InfiniteGalois.profiniteGalGrp F (SeparableClosure F))
    (A := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1))
    (B := rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)
    (W := rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell ((n + 1) + 1))
    (P := rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell (n + 1))
    (Q := rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1)
    (T := rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell ((n + 1) + 1))
    (GaloisUnits.retainedRootsTensorSuccTopRepIso F (SeparableClosure F) ell (n + 1))
    (GaloisUnits.retainedRootsTensorPowerTopRepIso F (SeparableClosure F) ell ((n + 1) + 1)).hom
    (GaloisUnits.retainedRootsTensorPowerTopRepIso F (SeparableClosure F) ell (n + 1)).hom
    (GaloisUnits.retainedOriginalNormResidueLastBundledArrow F (SeparableClosure F) ell)
    (ModularDiscreteAction.modularPowerMultiply.{0, 0}
      (rootsModularCoefficient.{0, 0} F (SeparableClosure F) ell) (n + 1) 1)
    (GaloisUnits.retainedOriginalNormResidueBundledPairing_coefficient F (SeparableClosure F) ell (n + 1))
    (n + 1) 1

/-- The literal coefficient pairing gives the literal native cup. -/
private theorem retainedOriginalLiteralNativeCup_eq (F : Type) [Field F] (ell n p q : ℕ) :
    ModularDiscreteAction.modularCoefficientNativeCup.{0, 0}
      (ModularDiscreteAction.modularPowerMultiply.{0, 0}
        (rootsModularCoefficient.{0, 0} F (SeparableClosure F) ell) (n + 1) 1) p q =
      rootsModularNativeCup.{0, 0} F (SeparableClosure F) ell (n + 1) 1 p q := rfl

/-- The actual successor cup square with literal prefix and last-root endpoints. -/
private theorem retainedOriginalSuccessorCupComparison (F : Type) [Field F] (ell n : ℕ)
    (x : continuousCohomology.{0, 0, 0} (n + 1)
      (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1)))
    (y : continuousCohomology.{0, 0, 0} 1
      (rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell)) :
    retainedOriginalPowerCohomologyValue F ell ((n + 1) + 1) ((n + 1) + 1)
      (retainedOriginalSuccessorUnitorValue F ell n (retainedOriginalTensorCupValue F ell n x y)) =
    retainedOriginalNativeCupValue F ell n
      (retainedOriginalPowerCohomologyValue F ell (n + 1) (n + 1) x)
      (retainedOriginalRootCohomologyValue F ell 1 y) := by
  have h := retainedOriginalFieldLiteralCupFactory F ell n
  rw [retainedOriginalLiteralNativeCup_eq] at h
  dsimp (config := { instances := true, zetaDelta := true }) only [ModularDiscreteAction.toTopRep, Functor.comp_obj,
    ModularDiscreteAction.Coefficient, DiscreteContAction, ContAction] at h
  dsimp (config := { instances := true, zetaDelta := true }) only
    [retainedOriginalPowerCohomologyValue, retainedOriginalRootCohomologyValue,
     retainedOriginalNativeCupValue,
    retainedOriginalTensorCupValue, retainedOriginalSuccessorUnitorValue,
    retainedOriginalNormResidueCohomologyMap, retainedOriginalRootOneCohomologyMap]
  dsimp (config := { instances := true, zetaDelta := true }) only [ModularDiscreteAction.toTopRep, Functor.comp_obj,
    ModularDiscreteAction.Coefficient, DiscreteContAction, ContAction]
  dsimp (config := { instances := true, zetaDelta := true }) only
    [InfiniteGalois.profiniteGalGrp, ProfiniteGrp.of, Profinite.of, CompHausLike.of, TopCat.of] at h
  have hp := h x y
  clear h
  dsimp (config := { instances := true, zetaDelta := true }) only
    [InfiniteGalois.profiniteGalGrp, ProfiniteGrp.of, Profinite.of, CompHausLike.of, TopCat.of]
  convert hp using 1

private theorem retainedOriginalOrderedCupAppend (F : Type) [Field F] (ell : ℕ) (hell : IsUnit (ell : F)) (n : ℕ)
    (a : Fin ((n + 1) + 1) → Fˣ) :
    retainedOriginalNativeCupValue F ell n
      (OriginalNative.tensorSymbol F (SeparableClosure F) ell hell (n + 1)
        (fun i => Additive.ofMul (a i.castSucc)))
      (OriginalNative.tensorSymbol F (SeparableClosure F) ell hell 1
        (fun _ : Fin 1 => Additive.ofMul (a (Fin.last (n + 1))))) =
    OriginalNative.tensorSymbol F (SeparableClosure F) ell hell ((n + 1) + 1)
      (fun i => Additive.ofMul (a i)) := by
  have happ := OriginalNative.tensorSymbol_append F (SeparableClosure F) ell hell (n + 1) 1
    (fun i : Fin (n + 1) => Additive.ofMul (a i.castSucc))
    (fun _ : Fin 1 => Additive.ofMul (a (Fin.last (n + 1))))
  have htuple : Fin.append
      (fun i : Fin (n + 1) => Additive.ofMul (a i.castSucc))
      (fun _ : Fin 1 => Additive.ofMul (a (Fin.last (n + 1)))) =
      (fun i => Additive.ofMul (a i)) := by
    rw [Fin.append_right_eq_snoc]
    exact Fin.snoc_init_self (fun i => Additive.ofMul (a i))
  have hend := congrArg
    (OriginalNative.tensorSymbol F (SeparableClosure F) ell hell ((n + 1) + 1)) htuple
  dsimp only [retainedOriginalNativeCupValue] at ⊢
  generalize ha : rootsModularNativeCup.{0, 0} F (SeparableClosure F) ell (n + 1) 1 (n + 1) 1
    (OriginalNative.tensorSymbol F (SeparableClosure F) ell hell (n + 1)
      (fun i => Additive.ofMul (a i.castSucc)))
    (OriginalNative.tensorSymbol F (SeparableClosure F) ell hell 1
      (fun _ : Fin 1 => Additive.ofMul (a (Fin.last (n + 1))))) = aa at happ ⊢
  generalize hb : OriginalNative.tensorSymbol F (SeparableClosure F) ell hell ((n + 1) + 1)
    (Fin.append (fun i : Fin (n + 1) => Additive.ofMul (a i.castSucc))
      (fun _ : Fin 1 => Additive.ofMul (a (Fin.last (n + 1))))) = bb at happ hend
  generalize hc : OriginalNative.tensorSymbol F (SeparableClosure F) ell hell ((n + 1) + 1)
    (fun i => Additive.ofMul (a i)) = cc at hend ⊢
  clear ha hb hc
  dsimp only [OriginalNative.normResidueCohomology, rootsModularNativeCohomology,
    ModularDiscreteAction.toTopRep, Functor.comp_obj,
    ModularDiscreteAction.Coefficient, DiscreteContAction, ContAction] at aa bb cc happ hend ⊢
  exact happ.trans hend

/-- The original finite iteration through its canonical category-morphism function. -/
private def retainedOriginalFiniteIterCupFunction (F : Type) [Field F] (ell : ℕ) (L : FiniteGaloisKummerLayer F) (n : ℕ)
    (x : groupCohomology
      (rootsOfUnityZModRepTensorPower (K := F) (L := L) ell (n + 1)) (n + 1)) :
    continuousCohomology.{0, 0, 0} (n + 1)
      (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1)) :=
  (ConcreteCategory.hom (finiteGaloisKummerLayerIteratedCupContinuousInflation F ell L n))
    (groupCohomology.finiteDiscreteCohomologyLinearEquiv
      (rootsOfUnityZModRepTensorPower (K := F) (L := L) ell (n + 1)) (n + 1) x)

/-- The canonical source function is exactly the original finite-iteration linear map. -/
private theorem retainedOriginalFiniteIterCupFunction_eq
    (F : Type) [Field F] (ell : ℕ) (L : FiniteGaloisKummerLayer F) (n : ℕ)
    (x : groupCohomology
      (rootsOfUnityZModRepTensorPower (K := F) (L := L) ell (n + 1)) (n + 1)) :
    retainedOriginalFiniteIterCupFunction F ell L n x =
      finiteGaloisKummerLayerIteratedCupToContinuous F ell L n x := rfl

/-- The genuine finite successor cup has its direct source function and typed inverse-unitor target. -/
private theorem retainedOriginalFiniteSourceCupFunction
    (F : Type) [Field F] (ell : ℕ) (L : FiniteGaloisKummerLayer F) (n : ℕ)
    (z : groupCohomology (rootsOfUnityZModRepTensorPower (K := F) (L := L) ell (n + 1)) (n + 1))
    (t : groupCohomology (rootsOfUnityZModRep (K := F) (L := L) ell) 1) :
    retainedOriginalFiniteIterCupFunction F ell L (n + 1)
      ((groupCohomology.cup (InfiniteGalois.profiniteGalGrp F L) (ZMod ell)
        (rootsOfUnityZModRepTensorPower (K := F) (L := L) ell (n + 1))
        (rootsOfUnityZModRep (K := F) (L := L) ell) (n + 1) 1).hom (z ⊗ₜ[ZMod ell] t)) =
    retainedOriginalSuccessorUnitorValue F ell n
      (retainedOriginalTensorCupValue F ell n
        (retainedOriginalFiniteIterCupFunction F ell L n z)
        (ContinuousCohomology.map.{0, 0, 0}
          (finiteGaloisKummerLayerRestrictionContinuous F L)
          (finiteGaloisKummerLayerRootsTopRepTransition F ell L) 1
          (groupCohomology.finiteDiscreteCohomologyLinearEquiv
            (rootsOfUnityZModRep (K := F) (L := L) ell) 1 t))) := by
  have h := retainedOriginalFiniteSuccessorCup F ell L n z t
  dsimp only [retainedOriginalFiniteIterCupFunction, finiteGaloisKummerLayerIteratedCupContinuousInflation,
    retainedOriginalSuccessorUnitorValue, retainedOriginalTensorCupValue] at ⊢
  dsimp only [rootsOfUnityZModRepTensorPower, CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj] at h ⊢
  simp only [GaloisUnits.topModule_hom_apply_eq_toFun] at h ⊢
  exact h

/-- The canonical source function computes the same finite successor equation with the original linear map. -/
private theorem retainedOriginalFiniteSourceCupFunction_linear
    (F : Type) [Field F] (ell : ℕ) (L : FiniteGaloisKummerLayer F) (n : ℕ)
    (z : groupCohomology (rootsOfUnityZModRepTensorPower (K := F) (L := L) ell (n + 1)) (n + 1))
    (t : groupCohomology (rootsOfUnityZModRep (K := F) (L := L) ell) 1) :
    finiteGaloisKummerLayerIteratedCupToContinuous F ell L (n + 1)
      ((groupCohomology.cup (InfiniteGalois.profiniteGalGrp F L) (ZMod ell)
        (rootsOfUnityZModRepTensorPower (K := F) (L := L) ell (n + 1))
        (rootsOfUnityZModRep (K := F) (L := L) ell) (n + 1) 1).hom (z ⊗ₜ[ZMod ell] t)) =
    retainedOriginalSuccessorUnitorValue F ell n
      (retainedOriginalTensorCupValue F ell n
        (finiteGaloisKummerLayerIteratedCupToContinuous F ell L n z)
        (ContinuousCohomology.map.{0, 0, 0}
          (finiteGaloisKummerLayerRestrictionContinuous F L)
          (finiteGaloisKummerLayerRootsTopRepTransition F ell L) 1
          (groupCohomology.finiteDiscreteCohomologyLinearEquiv
            (rootsOfUnityZModRep (K := F) (L := L) ell) 1 t))) := by
  have h := retainedOriginalFiniteSourceCupFunction F ell L n z t
  simp only [retainedOriginalFiniteIterCupFunction_eq] at h
  exact h

/-- The three actual cup and symbol equalities compose at the literal native target object. -/
private theorem retainedOriginalTypedCupEqualityJoin (F : Type) [Field F] (ell n : ℕ)
    (x : continuousCohomology.{0, 0, 0} (n + 1)
      (rootsOfUnityZModRepTensorPowerTopRep (K := F) (L := SeparableClosure F) ell (n + 1)))
    (y : continuousCohomology.{0, 0, 0} 1
      (rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell))
    (ps : continuousCohomology.{0, 0, 0} (n + 1)
      (ModularDiscreteAction.toTopRep.{0, 0}.obj
        (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell (n + 1))))
    (rs : continuousCohomology.{0, 0, 0} 1
      (ModularDiscreteAction.toTopRep.{0, 0}.obj
        (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell 1)))
    (target : continuousCohomology.{0, 0, 0} ((n + 1) + 1)
      (ModularDiscreteAction.toTopRep.{0, 0}.obj
        (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell ((n + 1) + 1))))
    (hprefix : retainedOriginalPowerCohomologyValue F ell (n + 1) (n + 1) x = ps)
    (hroot : retainedOriginalRootCohomologyValue F ell 1 y = rs)
    (hs : retainedOriginalNativeCupValue F ell n ps rs = target) :
    retainedOriginalPowerCohomologyValue F ell ((n + 1) + 1) ((n + 1) + 1)
      (retainedOriginalSuccessorUnitorValue F ell n (retainedOriginalTensorCupValue F ell n x y)) = target := by
  have hcup := retainedOriginalSuccessorCupComparison F ell n x y
  have hpair := congrArg₂ (retainedOriginalNativeCupValue F ell n) hprefix hroot
  generalize hA : retainedOriginalPowerCohomologyValue F ell ((n + 1) + 1) ((n + 1) + 1)
    (retainedOriginalSuccessorUnitorValue F ell n (retainedOriginalTensorCupValue F ell n x y)) = aa at hcup ⊢
  generalize hB : retainedOriginalNativeCupValue F ell n
    (retainedOriginalPowerCohomologyValue F ell (n + 1) (n + 1) x)
    (retainedOriginalRootCohomologyValue F ell 1 y) = bb at hcup hpair
  generalize hC : retainedOriginalNativeCupValue F ell n ps rs = cc at hpair hs
  clear hA hB hC
  generalize hZ : continuousCohomology.{0, 0, 0} ((n + 1) + 1)
    (ModularDiscreteAction.toTopRep.{0, 0}.obj
      (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell ((n + 1) + 1))) = Z
    at aa bb cc target hcup hpair hs ⊢
  exact hcup.trans (hpair.trans hs)

/-- The coefficient comparison sends a finite ordered Kummer cup to the original native tensor symbol. -/
theorem retainedOriginalNormResidueCohomologyMap_finiteKummerIteratedCup
    (F : Type) [Field F] (ell : ℕ) (hell : IsUnit (ell : F))
    (L : FiniteGaloisKummerLayer F) (n : ℕ)
    (a : Fin (n + 1) → Fˣ) (d : Fin (n + 1) → Lˣ)
    (hpow : ∀ i, (d i : L) ^ ell = algebraMap F L (a i : F)) :
    retainedOriginalNormResidueCohomologyMap F ell (n + 1) (n + 1)
      (finiteGaloisKummerLayerIteratedCupToContinuous F ell L n
        (kernelKummerIteratedCupClassZMod F L ell n
          (fun i => (a i : F)) d hpow)) =
    OriginalNative.tensorSymbol F (SeparableClosure F) ell hell (n + 1)
      (fun i => Additive.ofMul (a i)) := by
  induction n with
  | zero =>
      exact retainedFiniteOne_normResidue F ell hell L a d hpow
  | succ n ih =>
      let Γ := InfiniteGalois.profiniteGalGrp F (SeparableClosure F)
      let ap : Fin (n + 1) → Fˣ := fun i => a i.castSucc
      let dp : Fin (n + 1) → Lˣ := fun i => d i.castSucc
      let hp : ∀ i, (dp i : L) ^ ell = algebraMap F L (ap i : F) :=
        fun i => hpow i.castSucc
      let al := a (Fin.last (n + 1))
      let dl := d (Fin.last (n + 1))
      let hl := hpow (Fin.last (n + 1))
      let z := kernelKummerIteratedCupClassZMod F L ell n
        (fun i => (ap i : F)) dp hp
      let t := kernelKummerH1ClassZMod F L ell (al : F) dl hl
      let x : continuousCohomology.{0, 0, 0} (k := ZMod ell) (G := Γ) (n + 1)
          (rootsOfUnityZModRepTensorPowerTopRep
            (K := F) (L := SeparableClosure F) ell (n + 1)) :=
        finiteGaloisKummerLayerIteratedCupToContinuous F ell L n z
      let y : continuousCohomology.{0, 0, 0} (k := ZMod ell) (G := Γ) 1
          (rootsOfUnityTopRep (K := F) (L := SeparableClosure F) ell) :=
        ContinuousCohomology.map.{0, 0, 0}
          (finiteGaloisKummerLayerRestrictionContinuous F L)
          (finiteGaloisKummerLayerRootsTopRepTransition F ell L) 1
          (groupCohomology.finiteDiscreteCohomologyLinearEquiv
            (rootsOfUnityZModRep (K := F) (L := L) ell) 1 t)
      let C := retainedOriginalPowerCohomologyValue F ell ((n + 1) + 1) ((n + 1) + 1)
      let U := fun u v => retainedOriginalSuccessorUnitorValue F ell n
        (retainedOriginalTensorCupValue F ell n u v)
      let i := finiteGaloisKummerLayerIteratedCupToContinuous F ell L (n + 1)
        ((groupCohomology.cup (InfiniteGalois.profiniteGalGrp F L) (ZMod ell)
          (rootsOfUnityZModRepTensorPower (K := F) (L := L) ell (n + 1))
          (rootsOfUnityZModRep (K := F) (L := L) ell) (n + 1) 1).hom (z ⊗ₜ[ZMod ell] t))
      let ps := OriginalNative.tensorSymbol F (SeparableClosure F) ell hell (n + 1)
        (fun j => Additive.ofMul (ap j))
      let rs := OriginalNative.tensorSymbol F (SeparableClosure F) ell hell 1
        (fun _ : Fin 1 => Additive.ofMul al)
      let target := OriginalNative.tensorSymbol F (SeparableClosure F) ell hell ((n + 1) + 1)
        (fun j => Additive.ofMul (a j))
      have hf := retainedOriginalFiniteSourceCupFunction_linear F ell L n z t
      have hpref := ih ap dp hp
      simp only [GaloisUnits.topModule_hom_apply_eq_toFun] at hpref
      have hroot := retainedOriginalFiniteRootOne_normResidue F ell hell L al dl hl
      simp only [GaloisUnits.topModule_hom_apply_eq_toFun] at hroot
      have hs := retainedOriginalOrderedCupAppend F ell hell n a
      have hc := retainedOriginalTypedCupEqualityJoin F ell n x y ps rs target hpref hroot hs
      change i = U x y at hf
      have hm := congrArg C hf
      dsimp only [C, U] at hm
      rw [kernelKummerIteratedCupClassZMod_succ]
      simp only [GaloisUnits.topModule_hom_apply_eq_toFun]
      change retainedOriginalPowerCohomologyValue F ell ((n + 1) + 1) ((n + 1) + 1) i = target
      generalize hA : retainedOriginalPowerCohomologyValue F ell ((n + 1) + 1) ((n + 1) + 1) i = aa at hm ⊢
      generalize hB : retainedOriginalPowerCohomologyValue F ell ((n + 1) + 1) ((n + 1) + 1)
        (retainedOriginalSuccessorUnitorValue F ell n (retainedOriginalTensorCupValue F ell n x y)) = bb at hm hc
      generalize hC : target = cc at hc ⊢
      clear hA hB hC
      dsimp only [OriginalNative.normResidueCohomology, rootsModularNativeCohomology]
        at aa bb cc hm hc ⊢
      generalize hZ : continuousCohomology.{0, 0, 0} ((n + 1) + 1)
        (ModularDiscreteAction.toTopRep.{0, 0}.obj
          (rootsModularTensorPower.{0, 0} F (SeparableClosure F) ell ((n + 1) + 1))) = Z
        at aa bb cc hm hc ⊢
      exact hm.trans hc

/-- The same original integral Milnor symbol is compared through its actual finite root choice. -/
private theorem retainedOriginalIntegralSymbol_normResidue (F : Type) [Field F] (ell : ℕ)
    (hell : IsUnit (ell : F)) (n : ℕ) (a : Fin (n + 1) → Fˣ) :
    retainedOriginalNormResidueCohomologyMap F ell (n + 1) (n + 1)
      (fieldUnitsContinuousKummerIteratedCupLift F ell n hell.ne_zero
        (symbolTuple F (n + 1) a)) =
    OriginalNative.normResidueIntegral F ell hell (n + 1)
      (symbolTuple F (n + 1) a) := by
  let c := fieldUnitKummerTupleChoice F ell (n + 1) a hell.ne_zero
  have hs := fieldUnitsContinuousKummerIteratedCupLift_symbolTuple F ell n hell.ne_zero a
  have hr := fieldUnitKummerIteratedCupColimit_continuous F ell n hell.ne_zero a c
  have hf := retainedOriginalNormResidueCohomologyMap_finiteKummerIteratedCup F ell hell c.layer n a c.root c.pow
  have hn := OriginalNative.normResidueIntegral_symbolTuple F ell hell (n + 1) a
  have hm := congrArg (retainedOriginalNormResidueCohomologyMap F ell (n + 1) (n + 1))
    (hs.trans hr)
  exact hm.trans (hf.trans hn.symm)

/-- The coefficient comparison sends the positive-degree integral Kummer lift to the original native map. -/
theorem retainedOriginalNormResidueCohomologyMap_kummerIteratedCupLift (F : Type) [Field F] (ell : ℕ)
    (hell : IsUnit (ell : F)) (n : ℕ) (x : MilnorK F (n + 1)) :
    retainedOriginalNormResidueCohomologyMap F ell (n + 1) (n + 1)
      (fieldUnitsContinuousKummerIteratedCupLift F ell n hell.ne_zero x) =
    OriginalNative.normResidueIntegral F ell hell (n + 1) x := by
  let C := retainedOriginalNormResidueCohomologyMap F ell (n + 1) (n + 1)
  let left := (C.hom.toAddMonoidHom.toIntLinearMap).comp
    (fieldUnitsContinuousKummerIteratedCupLift F ell n hell.ne_zero)
  let right := OriginalNative.normResidueIntegral F ell hell (n + 1)
  have hmaps : left = right := by
    apply symbolTuple_ext F
    intro a
    exact retainedOriginalIntegralSymbol_normResidue F ell hell n a
  exact congrArg (fun f => f x) hmaps

/-- The coefficient comparison sends the positive-degree modular Kummer lift to the original native map. -/
theorem retainedOriginalNormResidueCohomologyMap_kummerIteratedCupModLift (F : Type) [Field F] (ell : ℕ)
    (hell : IsUnit (ell : F)) (n : ℕ) (q : MilnorKRing.DegreeMod F (n + 1) ell) :
    retainedOriginalNormResidueCohomologyMap F ell (n + 1) (n + 1)
      (fieldUnitsContinuousKummerIteratedCupModLift F ell n hell.ne_zero q) =
    OriginalNative.normResidueMap F ell hell (n + 1) q := by
  obtain ⟨x, rfl⟩ := MilnorKRing.DegreeMod.mk_surjective F (n + 1) ell q
  rw [fieldUnitsContinuousKummerIteratedCupModLift_mk, OriginalNative.normResidueMap_mk]
  exact retainedOriginalNormResidueCohomologyMap_kummerIteratedCupLift F ell hell n x

private theorem retainedOriginalNormResidueCohomologyMap_bijective (F : Type) [Field F] (ell weight degree : ℕ) :
    Function.Bijective (retainedOriginalNormResidueCohomologyMap F ell weight degree) := by
  let e := (ContinuousCohomology.functor (ZMod ell)
    (InfiniteGalois.profiniteGalGrp F (SeparableClosure F)) degree).mapIso
    (GaloisUnits.retainedRootsTensorPowerTopRepIso F (SeparableClosure F) ell weight)
  change Function.Bijective e.hom
  exact ConcreteCategory.bijective_of_isIso e.hom

/-- In each positive degree, the Kummer lift modulo a unit coefficient is bijective exactly when
the original native norm-residue map is bijective. -/
theorem fieldUnitsContinuousKummerIteratedCupModLift_bijective_iff_originalNative (F : Type) [Field F]
    (ell : ℕ) (hell : IsUnit (ell : F)) (n : ℕ) :
    Function.Bijective (fieldUnitsContinuousKummerIteratedCupModLift F ell n hell.ne_zero) ↔
      Function.Bijective (OriginalNative.normResidueMap F ell hell (n + 1)) := by
  have hcomp : (retainedOriginalNormResidueCohomologyMap F ell (n + 1) (n + 1) : _ → _) ∘
      (fieldUnitsContinuousKummerIteratedCupModLift F ell n hell.ne_zero : _ → _) =
        OriginalNative.normResidueMap F ell hell (n + 1) :=
    funext (retainedOriginalNormResidueCohomologyMap_kummerIteratedCupModLift F ell hell n)
  rw [← hcomp]
  exact ((retainedOriginalNormResidueCohomologyMap_bijective F ell (n + 1) (n + 1)).of_comp_iff'
    (fieldUnitsContinuousKummerIteratedCupModLift F ell n hell.ne_zero)).symm

end MilnorK
