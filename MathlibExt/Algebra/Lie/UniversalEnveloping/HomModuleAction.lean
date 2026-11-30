/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Module.HopfHomAction
public import MathlibExt.Algebra.Lie.UniversalEnveloping.HopfAlgebra
public import MathlibExt.Algebra.Lie.UniversalEnveloping.ModuleAction
public import MathlibExt.Algebra.Lie.UniversalEnveloping.TensorModuleAction
public import Mathlib.Algebra.Lie.TensorProduct

/-!
# Enveloping action on Hom coefficients and its tensor adjunction

The Hopf Hom representation through the actual antipode and coproduct agrees with the
extension of the native Lie action [x,f](m)=[x,f(m)]-f([x,m]). This equality holds for every
enveloping operator. Evaluation, currying and coefficient pre/postcomposition therefore
transport the genuine enveloping actions. The coefficient modules and all carrier universes
are independent, without finite generation, projectivity or flatness assumptions.
-/

@[expose] public section
noncomputable section

universe u v w w' w'' w3

open scoped TensorProduct

namespace LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- The coproduct/antipode Hom action is the actual extended Lie Hom action. -/
theorem homAction_eq :
    HopfAlgebra.homRepresentation (universalEnvelopingAction R L M)
      (universalEnvelopingAction R L N) = universalEnvelopingAction R L (M →ₗ[R] N) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro m
  change HopfAlgebra.homRepresentation (universalEnvelopingAction R L M)
    (universalEnvelopingAction R L N) (UniversalEnvelopingAlgebra.ι R x) f m =
      universalEnvelopingAction R L (M →ₗ[R] N) (UniversalEnvelopingAlgebra.ι R x) f m
  rw [HopfAlgebra.homRepresentation_primitive
    (universalEnvelopingAction R L M) (universalEnvelopingAction R L N)
    (UniversalEnvelopingAlgebra.isPrimitiveElem_ι R L x),
    universalEnvelopingAction_ι, universalEnvelopingAction_ι, universalEnvelopingAction_ι,
    LieHom.lie_apply]

/-- The native Hom Lie module and the genuine Hopf Hom module have the same operator action. -/
theorem homModule_eq :
    HopfAlgebra.homModule (universalEnvelopingAction R L M)
      (universalEnvelopingAction R L N) = universalEnvelopingModule R L (M →ₗ[R] N) :=
  congrArg (fun f : UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R (M →ₗ[R] N) =>
    Module.compHom (M →ₗ[R] N) f.toRingHom) (homAction_eq R L)

/-- Evaluation is enveloping-linear for the actual Hom/tensor coefficient actions. -/
def universalEnvelopingEval :
    letI := universalEnvelopingModule R L ((M →ₗ[R] N) ⊗[R] M)
    letI := universalEnvelopingModule R L N
    (M →ₗ[R] N) ⊗[R] M →ₗ[UniversalEnvelopingAlgebra R L] N := by
  letI := universalEnvelopingModule R L ((M →ₗ[R] N) ⊗[R] M)
  letI := universalEnvelopingModule R L N
  let e := TensorProduct.LieModule.liftLie (R := R) (L := L)
    (M := M →ₗ[R] N) (N := M) (P := N) (LieModuleHom.id : (M →ₗ[R] N) →ₗ⁅R,L⁆ M →ₗ[R] N)
  exact LieModuleHom.toUniversalEnvelopingLinearMap e

/-- The actual evaluation map retains each coefficient-map value. -/
theorem universalEnvelopingEval_tmul (f : M →ₗ[R] N) (m : M) :
    letI := universalEnvelopingModule R L ((M →ₗ[R] N) ⊗[R] M)
    letI := universalEnvelopingModule R L N
    universalEnvelopingEval R L (f ⊗ₜ[R] m) = f m := by
  change TensorProduct.LieModule.liftLie (R := R) (L := L)
    (M := M →ₗ[R] N) (N := M) (P := N) LieModuleHom.id (f ⊗ₜ[R] m) = f m
  rw [TensorProduct.LieModule.liftLie_apply, LieModuleHom.id_apply]

section Currying

variable {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

/-- Currying is the Hom/tensor adjunction for the extended enveloping coefficient actions. -/
def universalEnvelopingCurryEquiv :
    letI := universalEnvelopingModule R L (M ⊗[R] N)
    letI := universalEnvelopingModule R L P
    letI := universalEnvelopingModule R L M
    letI := universalEnvelopingModule R L (N →ₗ[R] P)
    (M ⊗[R] N →ₗ[UniversalEnvelopingAlgebra R L] P) ≃
      (M →ₗ[UniversalEnvelopingAlgebra R L] N →ₗ[R] P) := by
  letI := universalEnvelopingModule R L (M ⊗[R] N)
  letI := universalEnvelopingModule R L P
  letI := universalEnvelopingModule R L M
  letI := universalEnvelopingModule R L (N →ₗ[R] P)
  let curry : (M ⊗[R] N →ₗ⁅R,L⁆ P) ≃ (M →ₗ⁅R,L⁆ N →ₗ[R] P) :=
    (TensorProduct.LieModule.liftLie R L M N P).symm.toEquiv
  exact ((LieModuleHom.universalEnvelopingHomEquiv
    (R := R) (L := L) (M := M ⊗[R] N) (N := P)).symm.trans curry).trans
      (LieModuleHom.universalEnvelopingHomEquiv
        (R := R) (L := L) (M := M) (N := N →ₗ[R] P))

/-- Curried enveloping maps retain their value on every pure tensor. -/
theorem universalEnvelopingCurryEquiv_apply :
    letI := universalEnvelopingModule R L (M ⊗[R] N)
    letI := universalEnvelopingModule R L P
    letI := universalEnvelopingModule R L M
    letI := universalEnvelopingModule R L (N →ₗ[R] P)
    ∀ (f : M ⊗[R] N →ₗ[UniversalEnvelopingAlgebra R L] P) (m : M) (n : N),
      universalEnvelopingCurryEquiv R L f m n = f (m ⊗ₜ[R] n) := by
  intro f m n
  let fLie : M ⊗[R] N →ₗ⁅R,L⁆ P :=
    LieModuleHom.ofUniversalEnvelopingLinearMap (R := R) (L := L) f
  let e := TensorProduct.LieModule.liftLie R L M N P
  change (e.symm fLie) m n = f (m ⊗ₜ[R] n)
  have h := LieModuleHom.congr_fun (e.apply_symm_apply fLie) (m ⊗ₜ[R] n)
  change TensorProduct.LieModule.liftLie R L M N P (e.symm fLie) (m ⊗ₜ[R] n) =
    fLie (m ⊗ₜ[R] n) at h
  rw [TensorProduct.LieModule.liftLie_apply] at h
  exact h

end Currying

section CoefficientMaps

variable {M' : Type w''} [AddCommGroup M'] [Module R M'] [LieRingModule L M'] [LieModule R L M']
  {N' : Type w3} [AddCommGroup N'] [Module R N'] [LieRingModule L N'] [LieModule R L N']

/-- Actual coefficient Lie maps give an enveloping-linear contravariant/covariant Hom map. -/
def universalEnvelopingHomMap (f : M' →ₗ⁅R,L⁆ M) (g : N →ₗ⁅R,L⁆ N') :
    letI := universalEnvelopingModule R L (M →ₗ[R] N)
    letI := universalEnvelopingModule R L (M' →ₗ[R] N')
    (M →ₗ[R] N) →ₗ[UniversalEnvelopingAlgebra R L] M' →ₗ[R] N' := by
  letI := universalEnvelopingModule R L (M →ₗ[R] N)
  letI := universalEnvelopingModule R L (M' →ₗ[R] N')
  let e : (M →ₗ[R] N) →ₗ⁅R,L⁆ M' →ₗ[R] N' :=
    { toLinearMap := (LinearMap.compRight R g.toLinearMap).comp
        ((LinearMap.llcomp R M' M N).flip f.toLinearMap)
      map_lie' := by
        intro x h
        apply LinearMap.ext
        intro m
        change g.toLinearMap (⁅x, h⁆ (f m)) = ⁅x, g.toLinearMap.comp (h.comp f.toLinearMap)⁆ m
        simp only [LieHom.lie_apply, LinearMap.comp_apply, map_sub,
          LieModuleHom.coe_toLinearMap, LieModuleHom.map_lie] }
  exact LieModuleHom.toUniversalEnvelopingLinearMap e

/-- Hom coefficient transport is actual precomposition followed by postcomposition. -/
theorem universalEnvelopingHomMap_apply (f : M' →ₗ⁅R,L⁆ M) (g : N →ₗ⁅R,L⁆ N')
    (h : M →ₗ[R] N) (m : M') :
    letI := universalEnvelopingModule R L (M →ₗ[R] N)
    letI := universalEnvelopingModule R L (M' →ₗ[R] N')
    universalEnvelopingHomMap R L f g h m = g (h (f m)) := rfl

end CoefficientMaps

end LieModule
