/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Module.HopfTensorHomAdjunction
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Tactic.FinCases

/-!
# Permutation Hopf actions on torsion coefficients

The integral group algebra of permutations of three coordinates acts on functions with
values in ZMod 6. Two coordinate swaps give genuinely noncommuting operators. The Hom
action needs source precomposition through the antipode: omitting it changes a value from
one to zero. Scalar three survives, and twice that vector vanishes. The target is lifted to
a different universe. Evaluation, the tensor–Hom equivalence and coefficient naturality
are tested on these actual actions and values.

The concrete group algebra is cocommutative. The general source statements and proofs use
neither cocommutativity nor an inverse of the antipode; this client does not supply a
noncocommutative Hopf algebra example.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.HopfTensorHomAdjunction

private abbrev G := Equiv.Perm (Fin 3)
private abbrev A := MonoidAlgebra ℤ G
private abbrev M := Fin 3 → ZMod 6
private abbrev N := ULift.{1} M
private abbrev H := M →ₗ[ℤ] N
private abbrev X := ULift.{2} H

private def permutation : Representation ℤ G M where
  toFun g :=
    { toFun := fun v i => v (g.symm i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    funext i
    simp [Equiv.Perm.mul_apply]

local instance : Module A M := Module.compHom M permutation.asAlgebraHom.toRingHom

local instance : IsScalarTower ℤ A M where
  smul_assoc r a m := by
    change permutation.asAlgebraHom (r • a) m = r • permutation.asAlgebraHom a m
    rw [map_smul, LinearMap.smul_apply]

private def ρ : A →ₐ[ℤ] Module.End ℤ M := Algebra.lsmul ℤ ℤ M
private def σ : A →ₐ[ℤ] Module.End ℤ N := Algebra.lsmul ℤ ℤ N

local instance : Module A H := HopfAlgebra.homModule ρ σ
local instance : IsScalarTower ℤ A H := HopfAlgebra.homModuleScalarTower ρ σ
local instance : Module A (H ⊗[ℤ] M) :=
  Bialgebra.tensorModule (Algebra.lsmul ℤ ℤ H) ρ
local instance : IsScalarTower ℤ A (H ⊗[ℤ] M) :=
  Bialgebra.tensorModuleScalarTower (Algebra.lsmul ℤ ℤ H) ρ
local instance : Module A (X ⊗[ℤ] M) :=
  Bialgebra.tensorModule (Algebra.lsmul ℤ ℤ X) ρ
local instance : IsScalarTower ℤ A (X ⊗[ℤ] M) :=
  Bialgebra.tensorModuleScalarTower (Algebra.lsmul ℤ ℤ X) ρ

private def p : G := Equiv.swap 0 1
private def q : G := Equiv.swap 1 2
private def groupElement (g : G) : A := MonoidAlgebra.single g 1
private def basis (i : Fin 3) : M := fun j => if j = i then 1 else 0

private def project : M →ₗ[ℤ] M where
  toFun v i := if i = 0 then v 0 else 0
  map_add' v w := by
    funext i
    split_ifs <;> simp
  map_smul' z v := by
    funext i
    split_ifs <;> simp

private def projector : H := (ULift.moduleEquiv : N ≃ₗ[ℤ] M).symm.toLinearMap.comp project
private def lower : X →ₗ[A] H := (ULift.moduleEquiv : X ≃ₗ[A] H).toLinearMap
private def triple : N →ₗ[A] N := (3 : ℤ) • (LinearMap.id : N →ₗ[A] N)
private def negative : H →ₗ[A] H := (-1 : ℤ) • (LinearMap.id : H →ₗ[A] H)

private def evaluation : H ⊗[ℤ] M →ₗ[A] N := HopfAlgebra.tensorHomEval (A := A)
private def liftedEvaluation : X ⊗[ℤ] M →ₗ[A] N :=
  evaluation.comp (HopfAlgebra.tensorCoefficientMap lower (LinearMap.id : M →ₗ[A] M))

private theorem group_action (g : G) (v : M) :
    groupElement g • v = fun i => v (g.symm i) := by
  change permutation.asAlgebraHom (MonoidAlgebra.single g 1) v = _
  rw [Representation.asAlgebraHom_single_one]
  rfl

private theorem group_action_up (g : G) (v : M) :
    groupElement g • (ULift.up v : N) = ULift.up (fun i => v (g.symm i)) := by
  change ULift.up (groupElement g • v) = _
  rw [group_action]

private theorem hom_group_action (g : G) (f : H) (v : M) :
    HopfAlgebra.homRepresentation ρ σ (groupElement g) f v =
      groupElement g • f (groupElement g⁻¹ • v) := by
  change HopfAlgebra.homOperator ρ σ (Coalgebra.comul (groupElement g)) f v = _
  rw [(MonoidAlgebra.isGroupLikeElem_single_one (R := ℤ) (A := ℤ) g).comul_eq_tmul_self,
    HopfAlgebra.homOperator_tmul]
  simp only [groupElement, MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one]
  rfl

-- These are distinct permutations, rather than a commutative representation in disguise.
example : p * q ≠ q * p := by decide

example : (groupElement p • (groupElement q • basis 0)) 1 = (1 : ZMod 6) := by
  simp only [group_action]
  decide

example : (groupElement q • (groupElement p • basis 0)) 1 = (0 : ZMod 6) := by
  simp only [group_action]
  decide

example : groupElement p • (groupElement q • basis 0) ≠
    groupElement q • (groupElement p • basis 0) := by
  intro h
  have e := congrArg (fun v : M => v 1) h
  simp only [group_action] at e
  have : (1 : ZMod 6) = 0 := by simpa [p, q, basis] using e
  exact one_ne_zero this

-- The nonzero vector of scalar-three coefficients exhibits integral torsion.
example : ((3 : ℤ) • basis 0) 0 = (3 : ZMod 6) := by decide

example : (3 : ℤ) • basis 0 ≠ 0 := by
  intro h
  have e := congrArg (fun v : M => v 0) h
  have : (3 : ZMod 6) = 0 := by simpa [basis] using e
  exact (by decide : (3 : ZMod 6) ≠ 0) this

example : (2 : ℤ) • ((3 : ℤ) • basis 0) = 0 := by
  funext i
  fin_cases i <;> decide

-- Antipode-source precomposition is essential to the Hom action.
example : (HopfAlgebra.homRepresentation ρ σ (groupElement p)
    projector (groupElement p • basis 0)).down 1 = (1 : ZMod 6) := by
  rw [hom_group_action]
  simp only [group_action]
  change (groupElement p • (ULift.up (project
    (fun i => basis 0 (p.symm (p i))))) : N).down 1 = (1 : ZMod 6)
  rw [group_action_up]
  decide

example : (groupElement p • projector (groupElement p • basis 0)).down 1 =
    (0 : ZMod 6) := by
  rw [group_action]
  change (groupElement p • (ULift.up (project (fun i => basis 0 (p.symm i)))) : N).down 1 = _
  rw [group_action_up]
  decide

example : (HopfAlgebra.homRepresentation ρ σ (groupElement p)
    projector (groupElement p • basis 0)).down 1 ≠
    (groupElement p • projector (groupElement p • basis 0)).down 1 := by
  rw [hom_group_action]
  simp only [group_action]
  change (groupElement p • (ULift.up (project
      (fun i => basis 0 (p.symm (p i))))) : N).down 1 ≠
    (groupElement p • (ULift.up (project (fun i => basis 0 (p.symm i)))) : N).down 1
  rw [group_action_up, group_action_up]
  decide

-- Evaluation and its all-operator scalar law use the actual Hopf-linear map.
example : (evaluation (projector ⊗ₜ[ℤ] basis 0)).down 0 = (1 : ZMod 6) := by
  change (projector (basis 0)).down 0 = _
  decide

example (a : A) (t : H ⊗[ℤ] M) :
    evaluation (Bialgebra.tensorRepresentation (HopfAlgebra.homRepresentation ρ σ) ρ a t) =
      σ a (evaluation t) := HopfAlgebra.tensorHomEval_action a t

example : (evaluation (Bialgebra.tensorRepresentation (HopfAlgebra.homRepresentation ρ σ) ρ
    (groupElement p) (projector ⊗ₜ[ℤ] basis 0))).down 1 =
    (1 : ZMod 6) := by
  rw [HopfAlgebra.tensorHomEval_action]
  change (groupElement p • (ULift.up (project (basis 0)) : N)).down 1 = _
  rw [group_action_up]
  decide

-- Currying retains every actual evaluation value and the scalar-three coefficient change.
example (f : H) (m : M) :
    HopfAlgebra.tensorHomEquiv (A := A) evaluation f m = f m := rfl

example : (HopfAlgebra.tensorHomEquiv (A := A)
    (triple.comp evaluation) projector (basis 0)).down 0 = (3 : ZMod 6) := by
  change ((3 : ℤ) • projector (basis 0)).down 0 = _
  decide

example : (HopfAlgebra.tensorHomEquiv (A := A)).symm
    (HopfAlgebra.tensorHomEquiv (A := A) evaluation) = evaluation :=
  (HopfAlgebra.tensorHomEquiv (A := A)).symm_apply_apply evaluation

example : HopfAlgebra.tensorHomEquiv (A := A) (triple.comp evaluation) =
    (HopfAlgebra.homCoefficientMap (LinearMap.id : M →ₗ[A] M) triple).comp
      (HopfAlgebra.tensorHomEquiv (A := A) evaluation) := by
  have h := HopfAlgebra.tensorHomEquiv_naturality (A := A)
    (LinearMap.id : H →ₗ[A] H) (LinearMap.id : M →ₗ[A] M) triple evaluation
  simpa only [LinearMap.comp_id, LinearMap.id_comp,
    show HopfAlgebra.tensorCoefficientMap (LinearMap.id : H →ₗ[A] H)
      (LinearMap.id : M →ₗ[A] M) = LinearMap.id by
      apply LinearMap.restrictScalars_injective ℤ
      apply TensorProduct.ext'
      intro f m
      rfl] using h

-- A second independent coefficient universe participates in the same naturality square.
example : (liftedEvaluation ((ULift.up projector : X) ⊗ₜ[ℤ] basis 0)).down 0 =
    (1 : ZMod 6) := by
  change (projector (basis 0)).down 0 = _
  decide

example : (HopfAlgebra.tensorHomEquiv (A := A)
    (triple.comp liftedEvaluation) (ULift.up projector : X) (basis 0)).down 0 =
    (3 : ZMod 6) := by
  change ((3 : ℤ) • projector (basis 0)).down 0 = _
  decide

example : HopfAlgebra.tensorHomEquiv (A := A) (triple.comp liftedEvaluation) =
    (HopfAlgebra.homCoefficientMap (LinearMap.id : M →ₗ[A] M) triple).comp
      ((HopfAlgebra.tensorHomEquiv (A := A) evaluation).comp lower) := by
  have h := HopfAlgebra.tensorHomEquiv_naturality (A := A)
    lower (LinearMap.id : M →ₗ[A] M) triple evaluation
  simpa only [liftedEvaluation] using h

example : (HopfAlgebra.tensorHomEquiv (A := A)).symm
    ((HopfAlgebra.homCoefficientMap (LinearMap.id : M →ₗ[A] M) triple).comp
      ((HopfAlgebra.tensorHomEquiv (A := A) evaluation).comp lower)) =
    triple.comp liftedEvaluation := by
  have h := HopfAlgebra.tensorHomEquiv_symm_naturality (A := A)
    lower (LinearMap.id : M →ₗ[A] M) triple
      (HopfAlgebra.tensorHomEquiv (A := A) evaluation)
  simpa only [liftedEvaluation,
    (HopfAlgebra.tensorHomEquiv (A := A)).symm_apply_apply evaluation] using h

-- Coefficient maps retain their original values even on the torsion vector.
example : (HopfAlgebra.homCoefficientMap (LinearMap.id : M →ₗ[A] M) triple
    projector (basis 0)).down 0 = (3 : ZMod 6) := by
  change ((3 : ℤ) • projector (basis 0)).down 0 = _
  decide

example : (evaluation (HopfAlgebra.tensorCoefficientMap negative
    (LinearMap.id : M →ₗ[A] M) (projector ⊗ₜ[ℤ] basis 0))).down 0 =
    (5 : ZMod 6) := by
  change ((-1 : ℤ) • projector (basis 0)).down 0 = _
  decide

example : (evaluation (HopfAlgebra.tensorCoefficientMap negative
    (LinearMap.id : M →ₗ[A] M) (projector ⊗ₜ[ℤ] basis 0))).down 0 ≠
    (1 : ZMod 6) := by
  change ((-1 : ℤ) • projector (basis 0)).down 0 ≠ (1 : ZMod 6)
  decide

end MathlibExtTest.HopfTensorHomAdjunction
