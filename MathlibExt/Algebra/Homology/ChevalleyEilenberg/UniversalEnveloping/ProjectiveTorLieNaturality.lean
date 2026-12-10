/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveTensorComputation

/-!
# Projective CE computation of the native algebra-change Tor square

The canonical map is the general derived balanced tensor square along the
actual enveloping algebra homomorphism. The genuine lifted projective CE
resolutions compute that map through the native Lie-induced chain map and
its augmentation square. Cancellation agrees with the full right Lie and
coefficient chain map, retaining every signed differential.

Only the underlying Lie modules are projective. The coefficient map is
semilinear over the induced opposite-enveloping map; no coefficient
flatness, target comparison or preserving-projectives assumption on scalar
restriction is imposed.
-/

@[expose] public section
noncomputable section

universe u v v' w

open CategoryTheory CategoryTheory.Limits MulOpposite
open scoped TensorProduct ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Projective R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L'] [Module.Projective R L']
  (f : L →ₗ⁅R⁆ L')

local notation "U" => UniversalEnvelopingAlgebra R L
local notation "U'" => UniversalEnvelopingAlgebra R L'

variable (N : ModuleCat.{max u v v' w} Uᵐᵒᵖ)
  (N' : ModuleCat.{max u v v' w} U'ᵐᵒᵖ)
  (g : N →ₛₗ[((UniversalEnvelopingAlgebra.map R f).toRingHom).op] N')

local instance tensorSource_additive :
    (ModuleCat.BalancedTensor.functor R U N : ModuleCat.{max u v v' w} U ⥤
      ModuleCat.{max u v v' w} R).Additive := ModuleCat.BalancedTensor.additive R U N
local instance tensorTarget_additive :
    (ModuleCat.BalancedTensor.functor R U' N' : ModuleCat.{max u v v' w} U' ⥤
      ModuleCat.{max u v v' w} R).Additive := ModuleCat.BalancedTensor.additive R U' N'
local instance restriction_preservesHomology :
    (ModuleCat.restrictScalars.{max u v v' w} (UniversalEnvelopingAlgebra.map R f).toRingHom).PreservesHomology :=
  Functor.preservesHomologyOfExact _
local instance identity_preservesHomology :
    (𝟭 (ModuleCat.{max u v v' w} R)).PreservesHomology := Functor.preservesHomologyOfExact _

private theorem projectiveTensorAlongComponent_mk
    (X : ModuleCat.{max u v v' w} U') (m : N) (x : X) :
    letI : Module R ((ModuleCat.restrictScalars (UniversalEnvelopingAlgebra.map R f).toRingHom).obj X) :=
      Module.compHom ((ModuleCat.restrictScalars (UniversalEnvelopingAlgebra.map R f).toRingHom).obj X) (algebraMap R U)
    letI : Module R X := Module.compHom X (algebraMap R U')
    (ModuleCat.BalancedTensor.Along.component R (UniversalEnvelopingAlgebra.map R f)
      (rightCoefficientGroundMap R L f g) (fun a m => g.map_smulₛₗ (op a) m) X).hom
        (TensorProduct.Balanced.mk R U N
          ((ModuleCat.restrictScalars (UniversalEnvelopingAlgebra.map R f).toRingHom).obj X) m x) =
      TensorProduct.Balanced.mk R U' N' X (g m) x := by
  rfl

/-- The chain map inserted into the independent canonical derived square. -/
def projectiveRightTensorLieResolutionMapAt :
    projectiveRightTensorEnvelopingComplexAt.{u, v, v', w} R L N ⟶ projectiveRightTensorEnvelopingComplexAt.{u, v', v, w} R L' N' :=
  ((ModuleCat.BalancedTensor.functor R U N : (ModuleCat.{max u v v' w} (UniversalEnvelopingAlgebra R L)) ⥤
    ModuleCat.{max u v v' w} R).mapHomologicalComplex (ComplexShape.down ℕ)).map
    (projectiveLiftedEnvelopingLieComplexMap.{u, v, v', w} R L f) ≫
    (Functor.mapSquareHomologicalComplex
      (ModuleCat.restrictScalars.{max u v v' w} ((UniversalEnvelopingAlgebra.map R f).toRingHom))
      (𝟭 (ModuleCat.{max u v v' w} R))
      (ModuleCat.BalancedTensor.functor R U N : (ModuleCat.{max u v v' w} (UniversalEnvelopingAlgebra R L)) ⥤
      ModuleCat.{max u v v' w} R)
      (ModuleCat.BalancedTensor.functor R U' N' : (ModuleCat.{max u v v' w} (UniversalEnvelopingAlgebra R L')) ⥤
      ModuleCat.{max u v v' w} R)
      (ModuleCat.BalancedTensor.groundAlongSquare R (UniversalEnvelopingAlgebra.map R f) (rightCoefficientGroundMap R L f g) (fun a m => g.map_smulₛₗ (op a) m))).app
        (liftedEnvelopingProjectiveResolutionOfProjective.{u, v', max u v v' w} R L').complex

/-- Cancellation commutes with the joint CE Lie/coefficient map. The semilinear enveloping algebra
action law is used on its pure representatives. -/
theorem projectiveRightTensorCoefficientIsoAt_lie_naturality :
    projectiveRightTensorLieResolutionMapAt R L f N N' g ≫ (projectiveRightTensorCoefficientIsoAt.{u, v', v, w} R L' N').hom =
      (projectiveRightTensorCoefficientIsoAt.{u, v, v', w} R L N).hom ≫ rightEnvelopingCoefficientLieComplexMap R L f g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply TensorProduct.Balanced.hom_ext
  intro m z
  let X := (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).complex.X n
  let X' := (liftedEnvelopingProjectiveResolutionOfProjective.{u, v', max u v v' w} R L').complex.X n
  letI : Module R X := Module.compHom X (algebraMap R U)
  letI : Module R X' := Module.compHom X' (algebraMap R U')
  let A := ((projectiveRightTensorLieResolutionMapAt R L f N N' g ≫
    (projectiveRightTensorCoefficientIsoAt.{u, v', v, w} R L' N').hom).f n).hom.comp
      (TensorProduct.Balanced.mk R U N X m)
  let B := (((projectiveRightTensorCoefficientIsoAt.{u, v, v', w} R L N).hom ≫
    rightEnvelopingCoefficientLieComplexMap R L f g).f n).hom.comp
      (TensorProduct.Balanced.mk R U N X m)
  change A z = B z
  cases z with
  | up z =>
      induction z using TensorProduct.induction_on with
      | zero =>
          change A 0 = B 0
          exact A.map_zero.trans B.map_zero.symm
      | add z z' hz hz' =>
          change A (ULift.up z + ULift.up z') = B (ULift.up z + ULift.up z')
          exact (A.map_add _ _).trans ((congrArg₂ (fun x y => x + y) hz hz').trans
            (B.map_add _ _).symm)
      | tmul x u =>
          let y : (envelopingComplex R L').X n :=
            exteriorPower.map n f.toLinearMap x ⊗ₜ[R] UniversalEnvelopingAlgebra.map R f u
          have hWord := envelopingLieTermMap_tmul R L f n x u
          have hComponent := projectiveTensorAlongComponent_mk R L f N N' g X' m (ULift.up y)
          have hLeft := (congrArg (projectiveRightTensorCoordinatesAt.{u, v', v, w} R L' N' n)
            hComponent).trans (projectiveRightTensorCoordinatesAt_mk_tmul.{u, v', v, w} R L' N' n
              (g m) (exteriorPower.map n f.toLinearMap x) (UniversalEnvelopingAlgebra.map R f u))
          have hRight := (congrArg ((rightEnvelopingCoefficientLieComplexMap R L f g).f n).hom
            (projectiveRightTensorCoordinatesAt_mk_tmul.{u, v, v', w} R L N n m x u)).trans
              (rightEnvelopingCoefficientLieComplexMap_f_tmul R L f g n x (op u • m))
          have hAction : op (UniversalEnvelopingAlgebra.map R f u) • g m = g (op u • m) :=
            (g.map_smulₛₗ (op u) m).symm
          change projectiveRightTensorCoordinatesAt.{u, v', v, w} R L' N' n
            ((ModuleCat.BalancedTensor.Along.component R (UniversalEnvelopingAlgebra.map R f) (rightCoefficientGroundMap R L f g) (fun a m => g.map_smulₛₗ (op a) m) X').hom
              (TensorProduct.Balanced.mk R U N
                ((ModuleCat.restrictScalars (UniversalEnvelopingAlgebra.map R f).toRingHom).obj X') m
                  (ULift.up (envelopingLieTermMap R L f n (x ⊗ₜ[R] u))))) = _
          exact (congrArg (fun t : (envelopingComplex R L').X n =>
            projectiveRightTensorCoordinatesAt.{u, v', v, w} R L' N' n
              ((ModuleCat.BalancedTensor.Along.component R (UniversalEnvelopingAlgebra.map R f) (rightCoefficientGroundMap R L f g) (fun a m => g.map_smulₛₗ (op a) m) X').hom
                (TensorProduct.Balanced.mk R U N
                  ((ModuleCat.restrictScalars (UniversalEnvelopingAlgebra.map R f).toRingHom).obj X') m
                    (ULift.up t)))) hWord).trans
                      (hLeft.trans ((congrArg (fun t : rightCoefficients R L' N' =>
                        exteriorPower.map n f.toLinearMap x ⊗ₜ[R] t) hAction).trans hRight.symm))

/-- Full Lie/coefficient naturality of the CE/Tor computation. The Tor map is the independently
defined scalar-change derived square. -/
theorem projectiveRightCoefficientHomologyIsoTorAt_lie_naturality (n : ℕ) :
    HomologicalComplex.homologyMap (rightEnvelopingCoefficientLieComplexMap R L f g) n ≫
      (projectiveRightCoefficientHomologyIsoTorAt.{u, v', v, w} R L' N' n).hom =
        (projectiveRightCoefficientHomologyIsoTorAt.{u, v, v', w} R L N n).hom ≫ (((ModuleCat.BalancedTensor.functor R U N : ModuleCat.{max u v v' w} U ⥤ ModuleCat.{max u v v' w} R).leftDerived n).map (liftedEnvelopingTrivialLieMap.{u, v, v', w} R L f) ≫ (ModuleCat.BalancedTensor.derivedAlongSquare R (UniversalEnvelopingAlgebra.map R f) (rightCoefficientGroundMap R L f g) (fun a m => g.map_smulₛₗ (op a) m) n).app (liftedEnvelopingTrivial.{u, v', max u v v' w} R L')) := by
  let e := projectiveRightTensorCoefficientIsoAt.{u, v, v', w} R L N
  let e' := projectiveRightTensorCoefficientIsoAt.{u, v', v, w} R L' N'
  let a := projectiveRightTensorLieResolutionMapAt R L f N N' g
  let b := rightEnvelopingCoefficientLieComplexMap R L f g
  have h : b ≫ e'.inv = e.inv ≫ a := by
    apply (cancel_epi e.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← projectiveRightTensorCoefficientIsoAt_lie_naturality,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hH : HomologicalComplex.homologyMap b n ≫ HomologicalComplex.homologyMap e'.inv n =
      HomologicalComplex.homologyMap e.inv n ≫ HomologicalComplex.homologyMap a n := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun f => HomologicalComplex.homologyMap f n) h
  unfold ModuleCat.BalancedTensor.derivedAlongSquare
  rw [Functor.leftDerivedSquareHom_eq_with_source_lift
    (ModuleCat.restrictScalars.{max u v v' w} ((UniversalEnvelopingAlgebra.map R f).toRingHom))
      (𝟭 (ModuleCat.{max u v v' w} R))
      (ModuleCat.BalancedTensor.functor R U N : (ModuleCat.{max u v v' w} (UniversalEnvelopingAlgebra R L)) ⥤
      ModuleCat.{max u v v' w} R)
      (ModuleCat.BalancedTensor.functor R U' N' : (ModuleCat.{max u v v' w} (UniversalEnvelopingAlgebra R L')) ⥤
      ModuleCat.{max u v v' w} R) (ModuleCat.BalancedTensor.groundAlongSquare R (UniversalEnvelopingAlgebra.map R f) (rightCoefficientGroundMap R L f g) (fun a m => g.map_smulₛₗ (op a) m)) n
      (liftedEnvelopingTrivialLieMap.{u, v, v', w} R L f)
        (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L)
        (liftedEnvelopingProjectiveResolutionOfProjective.{u, v', max u v v' w} R L')
        (projectiveLiftedEnvelopingLieComplexMap.{u, v, v', w} R L f)
      (projectiveLiftedEnvelopingLieComplexMap_augmentation.{u, v, v', w} R L f),
    HomologicalComplex.mapHomologyFunctorIso_id_hom]
  change HomologicalComplex.homologyMap b n ≫
      (HomologicalComplex.homologyMap e'.inv n ≫
        ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v', max u v v' w} R L').isoLeftDerivedObj
        (ModuleCat.BalancedTensor.functor R U' N' : (ModuleCat.{max u v v' w} (UniversalEnvelopingAlgebra R L')) ⥤
        ModuleCat.{max u v v' w} R) n).inv) =
    (HomologicalComplex.homologyMap e.inv n ≫
      ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).isoLeftDerivedObj
      (ModuleCat.BalancedTensor.functor R U N : (ModuleCat.{max u v v' w} (UniversalEnvelopingAlgebra R L)) ⥤
      ModuleCat.{max u v v' w} R) n).inv) ≫
      (((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).isoLeftDerivedObj
        (ModuleCat.BalancedTensor.functor R U N : (ModuleCat.{max u v v' w} (UniversalEnvelopingAlgebra R L)) ⥤
        ModuleCat.{max u v v' w} R) n).hom ≫ HomologicalComplex.homologyMap a n ≫
        ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v', max u v v' w} R L').isoLeftDerivedObj
          (ModuleCat.BalancedTensor.functor R U' N' : (ModuleCat.{max u v v' w} (UniversalEnvelopingAlgebra R L')) ⥤
          ModuleCat.{max u v v' w} R) n).inv)
  let eP := (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).isoLeftDerivedObj
    (ModuleCat.BalancedTensor.functor R U N) n
  let eQ := (liftedEnvelopingProjectiveResolutionOfProjective.{u, v', max u v v' w} R L').isoLeftDerivedObj
    (ModuleCat.BalancedTensor.functor R U' N') n
  have cancel {W X Y Z V : ModuleCat.{max u v v' w} R}
      (a : W ⟶ X) (e : Y ≅ X) (b : X ⟶ Z) (c : Z ⟶ V) :
      (a ≫ e.inv) ≫ (e.hom ≫ b ≫ c) = a ≫ b ≫ c := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ eQ.inv) hH).trans
      (((Category.assoc _ _ _).trans
        (cancel (HomologicalComplex.homologyMap e.inv n) eP
          (HomologicalComplex.homologyMap a n) eQ.inv)).symm))

end ChevalleyEilenberg
