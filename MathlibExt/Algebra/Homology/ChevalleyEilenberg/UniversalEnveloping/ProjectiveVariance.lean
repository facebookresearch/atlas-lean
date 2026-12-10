/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveExtComparison
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.Variance

/-!
# Projective enveloping CE maps under Lie and algebra restriction

A Lie homomorphism induces the native semilinear enveloping chain map.
Lift it to the genuine projective resolutions in their common working
universe and restrict the target along the actual enveloping algebra map.
The augmentation square retains the native twice-lifted trivial-module map.
No freeness of either Lie module or coefficient property is assumed.
-/

@[expose] public section
noncomputable section

universe u v v' w

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Projective R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L'] [Module.Projective R L']
  (f : L →ₗ⁅R⁆ L')

local notation "U" => UniversalEnvelopingAlgebra R L
local notation "U'" => UniversalEnvelopingAlgebra R L'

/-- The lifted semilinear map between enveloping resolution terms.

For projective underlying modules of `L` and `L'`, lifting the semilinear Lie term map gives a map
between their resolution terms in the joint carrier universe. -/
def projectiveLiftedEnvelopingLieTermMap (n : ℕ) :
    (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).complex.X n
      →ₛₗ[((UniversalEnvelopingAlgebra.map R f).toRingHom)]
      (liftedEnvelopingProjectiveResolutionOfProjective.{u, v', max u v v' w} R L').complex.X n :=
  (ULift.moduleEquiv : ULift.{max u v v' w} ((envelopingComplex R L').X n) ≃ₗ[U']
    (envelopingComplex R L').X n).symm.toLinearMap.comp
      ((envelopingLieTermMap R L f n).comp
        (ULift.moduleEquiv : ULift.{max u v v' w} ((envelopingComplex R L).X n) ≃ₗ[U]
          (envelopingComplex R L).X n).toLinearMap)

/-- The coefficient formula for a lifted enveloping Lie map.

The lifted degree map sends `ULift.up z` to `ULift.up` of the enveloping Lie term map applied
to `z`. -/
theorem projectiveLiftedEnvelopingLieTermMap_up (n : ℕ) (z : (envelopingComplex R L).X n) :
    projectiveLiftedEnvelopingLieTermMap R L f n (ULift.up z) =
      ULift.up (envelopingLieTermMap R L f n z) := rfl

/-- The Lie-induced map into a scalar-restricted target resolution.

For projective underlying modules of `L` and `L'`, the lifted degree maps form a chain map from the
source enveloping resolution to the target resolution restricted along `U(f)`. -/
def projectiveLiftedEnvelopingLieComplexMap :
    (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).complex ⟶
      ((ModuleCat.restrictScalars
        ((UniversalEnvelopingAlgebra.map R f).toRingHom)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj
      (liftedEnvelopingProjectiveResolutionOfProjective.{u, v', max u v v' w} R L').complex where
  f n := ModuleCat.semilinearMapAddEquiv ((UniversalEnvelopingAlgebra.map R f).toRingHom)
    ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).complex.X n)
    ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v', max u v v' w} R L').complex.X n)
    (projectiveLiftedEnvelopingLieTermMap R L f n)
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    apply ModuleCat.hom_ext
    ext z
    change ULift.up (((envelopingComplex R L').d (j + 1) j).hom
      (envelopingLieTermMap R L f (j + 1) z.down)) =
        ULift.up (envelopingLieTermMap R L f j
          (((envelopingComplex R L).d (j + 1) j).hom z.down))
    exact (congrArg ULift.up (envelopingLieTermMap_d_apply R L f j z.down)).symm


/-- The tensor formula for a lifted enveloping augmentation.

In degree zero, the lifted augmentation sends `up(x ⊗ u)` to the twice-lifted scalar
`(exteriorPower.zeroEquiv x) • ε(u)`, where `ε : U_R(L) → R` is the enveloping augmentation. -/
theorem projectiveLiftedEnvelopingAugmentation_tmul (x : ⋀[R]^0 L) (u : regularCoefficients R L) :
    ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).π.f 0).hom
      (ULift.up (x ⊗ₜ[R] u)) =
      ULift.up (ULift.up ((exteriorPower.zeroEquiv R L x) •
        UniversalEnvelopingAlgebra.augmentation R L u)) := by
  rw [liftedEnvelopingProjectiveResolutionOfProjective_π_f_zero.{u, v, max u v v' w}]
  change ULift.up ((envelopingAugmentation R L).f 0
    (x ⊗ₜ[R] u)) = _
  rw [envelopingAugmentation_f_zero]
  let p : (envelopingComplex R L).X 0 := x ⊗ₜ[R] u
  have h := envelopingAugmentationComponent_apply R L p
  have hZero := envelopingZeroEquiv_tmul R L x u
  have hValue : envelopingAugmentationComponent R L p =
      ULift.up ((exteriorPower.zeroEquiv R L x) • UniversalEnvelopingAlgebra.augmentation R L u) :=
    h.trans (congrArg ULift.up
      ((congrArg (UniversalEnvelopingAlgebra.augmentation R L) hZero).trans
        ((UniversalEnvelopingAlgebra.augmentation R L).toLinearMap.map_smul _ _)))
  exact congrArg ULift.up hValue

/-- The augmentation square for lifted enveloping Lie maps.

For a Lie map between projective underlying modules, the lifted resolution map followed by the
restricted target augmentation equals the source augmentation followed by the lifted trivial-
module map. -/
theorem projectiveLiftedEnvelopingLieComplexMap_augmentation :
    projectiveLiftedEnvelopingLieComplexMap R L f ≫ Functor.mapChainAugmentation
      (ModuleCat.restrictScalars ((UniversalEnvelopingAlgebra.map R f).toRingHom))
        (liftedEnvelopingProjectiveResolutionOfProjective.{u, v', max u v v' w} R L').π =
      (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).π ≫
        (ChainComplex.single₀ (ModuleCat.{max u v v' w} U)).map
        (liftedEnvelopingTrivialLieMap R L f) := by
  apply (ChainComplex.toSingle₀Equiv
    (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).complex
    ((ModuleCat.restrictScalars ((UniversalEnvelopingAlgebra.map R f).toRingHom)).obj
      (liftedEnvelopingTrivial.{u, v', max u v v' w} R L'))).injective
  apply Subtype.ext
  change (projectiveLiftedEnvelopingLieComplexMap R L f).f 0 ≫
      (Functor.mapChainAugmentation
        (ModuleCat.restrictScalars ((UniversalEnvelopingAlgebra.map R f).toRingHom))
        (liftedEnvelopingProjectiveResolutionOfProjective.{u, v', max u v v' w} R L').π).f 0 =
    (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).π.f 0 ≫
      liftedEnvelopingTrivialLieMap R L f
  rw [Functor.mapChainAugmentation_f_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let A := ((projectiveLiftedEnvelopingLieComplexMap R L f).f 0 ≫
    (ModuleCat.restrictScalars ((UniversalEnvelopingAlgebra.map R f).toRingHom)).map
      ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v', max u v v' w} R L').π.f 0)).hom
  let B := ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).π.f 0 ≫
    liftedEnvelopingTrivialLieMap R L f).hom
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
          change ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v', max u v v' w} R L').π.f 0).hom
            (ULift.up (envelopingLieTermMap R L f 0 (x ⊗ₜ[R] u))) =
              (liftedEnvelopingTrivialLieMap R L f).hom
                (((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).π.f 0).hom
                  (ULift.up (x ⊗ₜ[R] u)))
          rw [envelopingLieTermMap_tmul, projectiveLiftedEnvelopingAugmentation_tmul.{u, v', v, w},
            projectiveLiftedEnvelopingAugmentation_tmul.{u, v, v', w}, exteriorZeroCoordinates_map]
          apply ULift.ext
          apply ULift.ext
          have h := congrArg (fun a : U →ₐ[R] R => a u)
            (UniversalEnvelopingAlgebra.augmentation_naturality R f)
          change UniversalEnvelopingAlgebra.augmentation R L'
            (UniversalEnvelopingAlgebra.map R f u) =
        UniversalEnvelopingAlgebra.augmentation R L u at h
          rw [h]
          rfl

end ChevalleyEilenberg
