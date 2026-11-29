/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Module.BialgebraTensorAction
public import MathlibExt.Algebra.Lie.UniversalEnveloping.Bialgebra
public import MathlibExt.Algebra.Lie.UniversalEnveloping.CoefficientTransport
public import MathlibExt.Algebra.Lie.ModuleULift
public import Mathlib.Algebra.Lie.TensorProduct

/-!
# Coproduct and diagonal Lie tensor actions

The enveloping action extended from the native diagonal Lie action on M ⊗_R N equals the
bialgebra tensor action through the actual coproduct, for every enveloping operator. Tensor
maps intertwining Lie maps retain that coefficient action. Native tensor associativity and
independently chosen coefficient lift heights give enveloping-linear equivalences.
-/

@[expose] public section
noncomputable section

universe u v v' w w' w'' w3 z z₁ z₂

open scoped TensorProduct

namespace LieModule

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- The genuine coproduct action is the extension of the native diagonal Lie tensor action. -/
theorem tensorAction_eq :
    Bialgebra.tensorRepresentation (universalEnvelopingAction R L M)
      (universalEnvelopingAction R L N) = universalEnvelopingAction R L (M ⊗[R] N) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  apply TensorProduct.ext'
  intro m n
  change Bialgebra.tensorRepresentation (universalEnvelopingAction R L M)
    (universalEnvelopingAction R L N) (UniversalEnvelopingAlgebra.ι R x) (m ⊗ₜ[R] n) =
      universalEnvelopingAction R L (M ⊗[R] N) (UniversalEnvelopingAlgebra.ι R x) (m ⊗ₜ[R] n)
  rw [Bialgebra.tensorRepresentation_primitive
    (universalEnvelopingAction R L M) (universalEnvelopingAction R L N)
    (UniversalEnvelopingAlgebra.isPrimitiveElem_ι R L x),
    universalEnvelopingAction_ι, universalEnvelopingAction_ι, universalEnvelopingAction_ι,
    TensorProduct.LieModule.lie_tmul_right]

/-- The coproduct tensor module and the extended diagonal Lie module have identical actions. -/
theorem tensorModule_eq :
    Bialgebra.tensorModule (universalEnvelopingAction R L M)
      (universalEnvelopingAction R L N) = universalEnvelopingModule R L (M ⊗[R] N) :=
  congrArg (fun f : UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R (M ⊗[R] N) =>
    Module.compHom (M ⊗[R] N) f.toRingHom) (tensorAction_eq R L)

section Naturality

variable {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]
  {Q : Type w3} [AddCommGroup Q] [Module R Q] [LieRingModule L Q] [LieModule R L Q]

/-- Tensor coefficient maps commute with every coproduct-induced enveloping action. -/
theorem tensorAction_naturality (f : M →ₗ⁅R,L⁆ P) (g : N →ₗ⁅R,L⁆ Q)
    (a : UniversalEnvelopingAlgebra R L) (t : M ⊗[R] N) :
    TensorProduct.map f.toLinearMap g.toLinearMap
        (Bialgebra.tensorRepresentation (universalEnvelopingAction R L M)
          (universalEnvelopingAction R L N) a t) =
      Bialgebra.tensorRepresentation (universalEnvelopingAction R L P)
        (universalEnvelopingAction R L Q) a (TensorProduct.map f.toLinearMap g.toLinearMap t) := by
  rw [tensorAction_eq R L, tensorAction_eq R L]
  simpa only [← LieModuleHom.coe_toLinearMap, TensorProduct.LieModule.toLinearMap_map] using
    LieModuleHom.universalEnvelopingAction_map (TensorProduct.LieModule.map f g) a t

end Naturality

section LieNaturality

variable {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L' P] [LieModule R L' P]
  {Q : Type w3} [AddCommGroup Q] [Module R Q] [LieRingModule L' Q] [LieModule R L' Q]

/-- Joint Lie/coefficient tensor maps transport the actual enveloping operators through U(f). -/
theorem tensorAction_lieMap_naturality (f : L →ₗ⁅R⁆ L')
    (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (hh : ∀ x n, h ⁅x, n⁆ = ⁅f x, h n⁆)
    (a : UniversalEnvelopingAlgebra R L) (t : M ⊗[R] N) :
    TensorProduct.map g h (Bialgebra.tensorRepresentation (universalEnvelopingAction R L M)
        (universalEnvelopingAction R L N) a t) =
      Bialgebra.tensorRepresentation (universalEnvelopingAction R L' P)
        (universalEnvelopingAction R L' Q) (UniversalEnvelopingAlgebra.map R f a)
          (TensorProduct.map g h t) := by
  have ht (x : L) (t : M ⊗[R] N) :
      TensorProduct.map g h ⁅x, t⁆ = ⁅f x, TensorProduct.map g h t⁆ := by
    have hop : (TensorProduct.map g h).comp (LieModule.toEnd R L (M ⊗[R] N) x) =
        (LieModule.toEnd R L' (P ⊗[R] Q) (f x)).comp (TensorProduct.map g h) := by
      apply TensorProduct.ext'
      intro m n
      simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply,
        TensorProduct.LieModule.lie_tmul_right, TensorProduct.map_tmul, map_add, hg, hh]
    exact LinearMap.congr_fun hop t
  rw [tensorAction_eq R L, tensorAction_eq R L']
  exact LieHom.universalEnvelopingAction_intertwines f (TensorProduct.map g h) ht a t

end LieNaturality

private def tensorLiftLieEquiv :
    ULift.{z} (M ⊗[R] N) ≃ₗ⁅R,L⁆ ULift.{z₁} M ⊗[R] ULift.{z₂} N := by
  let e := (ULift.moduleEquiv : ULift.{z} (M ⊗[R] N) ≃ₗ[R] M ⊗[R] N).trans
    (TensorProduct.congr (ULift.moduleEquiv : ULift.{z₁} M ≃ₗ[R] M).symm
      (ULift.moduleEquiv : ULift.{z₂} N ≃ₗ[R] N).symm)
  let f := (TensorProduct.LieModule.map (ULift.upLieModuleHom L M R)
    (ULift.upLieModuleHom L N R)).comp (ULift.downLieModuleHom L (M ⊗[R] N) R)
  have hf : e.toLinearMap = f.toLinearMap := by
    simp only [e, f, LieModuleHom.toLinearMap_comp, TensorProduct.LieModule.toLinearMap_map,
      TensorProduct.toLinearMap_congr] <;> rfl
  exact
    { toLinearMap := e.toLinearMap
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_lie' := by
        intro x t
        change e.toLinearMap ⁅x, t⁆ = ⁅x, e.toLinearMap t⁆
        rw [hf]
        exact f.map_lie x t }

/-- Whole-tensor and coefficient lifts are equivalent as enveloping modules. -/
def universalEnvelopingTensorLiftEquiv :
    letI := universalEnvelopingModule R L (ULift.{z} (M ⊗[R] N))
    letI := universalEnvelopingModule R L (ULift.{z₁} M ⊗[R] ULift.{z₂} N)
    ULift.{z} (M ⊗[R] N) ≃ₗ[UniversalEnvelopingAlgebra R L]
      ULift.{z₁} M ⊗[R] ULift.{z₂} N := by
  letI := universalEnvelopingModule R L (ULift.{z} (M ⊗[R] N))
  letI := universalEnvelopingModule R L (ULift.{z₁} M ⊗[R] ULift.{z₂} N)
  let e := tensorLiftLieEquiv (R := R) (L := L) (M := M) (N := N)
  exact
    { toLinearMap := LieModuleHom.toUniversalEnvelopingLinearMap e.toLieModuleHom
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }

/-- The tensor/lift comparison retains the actual coefficient values in both factors. -/
theorem universalEnvelopingTensorLiftEquiv_up_tmul (m : M) (n : N) :
    letI := universalEnvelopingModule R L (ULift.{z} (M ⊗[R] N))
    letI := universalEnvelopingModule R L (ULift.{z₁} M ⊗[R] ULift.{z₂} N)
    universalEnvelopingTensorLiftEquiv R L (ULift.up (m ⊗ₜ[R] n)) =
      ULift.up m ⊗ₜ[R] ULift.up n := by
  change TensorProduct.congr (ULift.moduleEquiv : ULift.{z₁} M ≃ₗ[R] M).symm
    (ULift.moduleEquiv : ULift.{z₂} N ≃ₗ[R] N).symm (m ⊗ₜ[R] n) = _
  rw [TensorProduct.congr_tmul]
  rfl

section Associator

variable {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

private def tensorAssocLieEquiv :
    (M ⊗[R] N) ⊗[R] P ≃ₗ⁅R,L⁆ M ⊗[R] (N ⊗[R] P) := by
  let e := TensorProduct.assoc R M N P
  exact
    { toLinearMap := e.toLinearMap
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_lie' := by
        intro x t
        have hop : e.toLinearMap.comp (LieModule.toEnd R L ((M ⊗[R] N) ⊗[R] P) x) =
            (LieModule.toEnd R L (M ⊗[R] (N ⊗[R] P)) x).comp e.toLinearMap := by
          apply TensorProduct.ext'
          intro mn p
          have h :
              (e.toLinearMap.comp (LieModule.toEnd R L ((M ⊗[R] N) ⊗[R] P) x)).comp
                  ((TensorProduct.mk R (M ⊗[R] N) P).flip p) =
                ((LieModule.toEnd R L (M ⊗[R] (N ⊗[R] P)) x).comp e.toLinearMap).comp
                  ((TensorProduct.mk R (M ⊗[R] N) P).flip p) := by
            apply TensorProduct.ext'
            intro m n
            change e ⁅x, (m ⊗ₜ[R] n) ⊗ₜ[R] p⁆ = ⁅x, e ((m ⊗ₜ[R] n) ⊗ₜ[R] p)⁆
            simp only [e, TensorProduct.LieModule.lie_tmul_right, map_add,
              TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul, add_assoc]
          exact LinearMap.congr_fun h mn
        exact LinearMap.congr_fun hop t }

/-- Native tensor associativity is linear over the extended enveloping action. -/
def universalEnvelopingTensorAssoc :
    letI := universalEnvelopingModule R L ((M ⊗[R] N) ⊗[R] P)
    letI := universalEnvelopingModule R L (M ⊗[R] (N ⊗[R] P))
    (M ⊗[R] N) ⊗[R] P ≃ₗ[UniversalEnvelopingAlgebra R L] M ⊗[R] (N ⊗[R] P) := by
  letI := universalEnvelopingModule R L ((M ⊗[R] N) ⊗[R] P)
  letI := universalEnvelopingModule R L (M ⊗[R] (N ⊗[R] P))
  let e := tensorAssocLieEquiv (R := R) (L := L) (M := M) (N := N) (P := P)
  exact
    { toLinearMap := LieModuleHom.toUniversalEnvelopingLinearMap e.toLieModuleHom
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }

/-- The enveloping associator retains the order and values of all three tensor factors. -/
theorem universalEnvelopingTensorAssoc_tmul (m : M) (n : N) (p : P) :
    letI := universalEnvelopingModule R L ((M ⊗[R] N) ⊗[R] P)
    letI := universalEnvelopingModule R L (M ⊗[R] (N ⊗[R] P))
    universalEnvelopingTensorAssoc R L ((m ⊗ₜ[R] n) ⊗ₜ[R] p) = m ⊗ₜ[R] (n ⊗ₜ[R] p) :=
  TensorProduct.assoc_tmul _ _ _ _ _ _ _

end Associator

private def tensorCommLieEquiv : M ⊗[R] N ≃ₗ⁅R,L⁆ N ⊗[R] M := by
  let e := TensorProduct.comm R M N
  exact
    { toLinearMap := e.toLinearMap
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_lie' := by
        intro x t
        have h : e.toLinearMap.comp (LieModule.toEnd R L (M ⊗[R] N) x) =
            (LieModule.toEnd R L (N ⊗[R] M) x).comp e.toLinearMap := by
          apply TensorProduct.ext'
          intro m n
          change e ⁅x, m ⊗ₜ[R] n⁆ = ⁅x, e (m ⊗ₜ[R] n)⁆
          simp only [e, TensorProduct.LieModule.lie_tmul_right, map_add, TensorProduct.comm_tmul]
          exact add_comm _ _
        exact LinearMap.congr_fun h t }

/-- Tensor exchange is linear over the genuine enveloping tensor action. -/
def universalEnvelopingTensorComm :
    letI := universalEnvelopingModule R L (M ⊗[R] N)
    letI := universalEnvelopingModule R L (N ⊗[R] M)
    M ⊗[R] N ≃ₗ[UniversalEnvelopingAlgebra R L] N ⊗[R] M := by
  letI := universalEnvelopingModule R L (M ⊗[R] N)
  letI := universalEnvelopingModule R L (N ⊗[R] M)
  let e := tensorCommLieEquiv (R := R) (L := L) (M := M) (N := N)
  exact
    { toLinearMap := LieModuleHom.toUniversalEnvelopingLinearMap e.toLieModuleHom
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }

private def tensorLeftUnitLieEquiv : TrivialLieModule R L R ⊗[R] M ≃ₗ⁅R,L⁆ M := by
  let e := (TensorProduct.congr (TrivialLieModule.equiv R L R) (LinearEquiv.refl R M)).trans
    (TensorProduct.lid R M)
  exact
    { toLinearMap := e.toLinearMap
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_lie' := by
        intro x t
        have h : e.toLinearMap.comp (LieModule.toEnd R L (TrivialLieModule R L R ⊗[R] M) x) =
            (LieModule.toEnd R L M x).comp e.toLinearMap := by
          apply TensorProduct.ext'
          intro r m
          change e ⁅x, r ⊗ₜ[R] m⁆ = ⁅x, e (r ⊗ₜ[R] m)⁆
          simp only [e, TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero,
            map_add, TensorProduct.zero_tmul, map_zero, zero_add, LinearEquiv.trans_apply,
            TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.lid_tmul, lie_smul]
        exact LinearMap.congr_fun h t }

/-- The trivial ground coefficient gives the tensor unit for enveloping-linear actions. -/
def universalEnvelopingTensorLeftUnit :
    letI := universalEnvelopingModule R L (TrivialLieModule R L R ⊗[R] M)
    letI := universalEnvelopingModule R L M
    TrivialLieModule R L R ⊗[R] M ≃ₗ[UniversalEnvelopingAlgebra R L] M := by
  letI := universalEnvelopingModule R L (TrivialLieModule R L R ⊗[R] M)
  letI := universalEnvelopingModule R L M
  let e := tensorLeftUnitLieEquiv (R := R) (L := L) (M := M)
  exact
    { toLinearMap := LieModuleHom.toUniversalEnvelopingLinearMap e.toLieModuleHom
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }

end LieModule
