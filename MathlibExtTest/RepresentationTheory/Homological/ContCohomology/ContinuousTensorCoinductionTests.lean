/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteCoefficientTensor
import MathlibExt.RepresentationTheory.Homological.ContCohomology.CoinducedAcyclicity
import MathlibExt.RepresentationTheory.Continuous.ContinuousHomology
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Module.Basic
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Ring

/-!
# A nontrivial continuous tensor action and coinduced coefficients

The discrete group C₂ acts on ZMod 3 by sign and on a second copy trivially. The tensor
coefficient has a nonzero pure tensor. Its generator action has detected value two, and the
actual coefficient map doubling the first factor has the same detected value. Joint action
continuity is supplied by the finite discrete topology. Forgetting coefficient topology
preserves this action, and positive continuous cohomology of its coinduced object is zero.
-/

open CategoryTheory
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

namespace ContinuousTensorCoinductionTests

private abbrev R := ZMod 3
private abbrev C := Multiplicative (ZMod 2)
private instance : TopologicalSpace R := ⊥
private instance : DiscreteTopology R := ⟨rfl⟩
private instance : TopologicalSpace C := ⊥
private instance : DiscreteTopology C := ⟨rfl⟩
private instance : IsTopologicalGroup C := inferInstance
private instance : LocallyCompactSpace C := inferInstance
private instance : CompactSpace C := inferInstance
private instance : TotallyDisconnectedSpace C := inferInstance
private instance : IsTopologicalAddGroup R := inferInstance
private instance : ContinuousSMul R R := inferInstance
private def s : C := Multiplicative.ofAdd (1 : ZMod 2)
private def sign (g : C) : R := if g = 1 then 1 else -1
private lemma sign_s : sign s = (2 : R) := by decide
private lemma sign_mul (g h : C) : sign (g * h) = sign g * sign h := by
  fin_cases g <;> fin_cases h <;> decide

private def signRepresentation : ContRepresentation R C R :=
  ContRepresentation.ofMonoidHom
    { toFun g := sign g • ContinuousLinearMap.id R R
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        simp [sign]
      map_mul' g h := by
        apply ContinuousLinearMap.ext
        intro x
        change sign (g * h) * x = sign g * (sign h * x)
        rw [sign_mul, mul_assoc] }

private abbrev A : TopRep.{0, 0, 0} R C := TopRep.of signRepresentation
private abbrev B : TopRep.{0, 0, 0} R C := TopRep.of (ContRepresentation.trivial R C R)
private abbrev T := ContinuousCohomology.discreteTensorCoefficient A B
private def detector : T →ₗ[R] R := (TensorProduct.lid R R).toLinearMap
private def pure : T := (1 : R) ⊗ₜ[R] (1 : R)

private lemma action_continuous_A :
    ((TopRep.toActionTopModFunc (k := R) (G := C)).obj A).IsContinuous := by
  apply (Action.isContinuous_def _).mpr
  change Continuous (fun p : C × R => sign p.1 * p.2)
  exact continuous_of_discreteTopology

private lemma action_continuous_B :
    ((TopRep.toActionTopModFunc (k := R) (G := C)).obj B).IsContinuous := by
  apply (Action.isContinuous_def _).mpr
  change Continuous (fun p : C × R => p.2)
  exact continuous_snd

private def double : A ⟶ A :=
  TopRep.ofHom
    { toContinuousLinearMap := (2 : R) • ContinuousLinearMap.id R R
      isIntertwining' g := by
        apply ContinuousLinearMap.ext
        intro x
        change 2 * (sign g * x) = sign g * (2 * x)
        ring }

private lemma pure_coordinate : detector pure = (1 : R) := by
  change (TensorProduct.lid R R) ((1 : R) ⊗ₜ[R] (1 : R)) = 1
  simp [smul_eq_mul]

example : pure ≠ 0 := by
  intro h
  have he := congrArg detector h
  rw [pure_coordinate, map_zero] at he
  exact one_ne_zero he

example : detector (T.ρ s pure) = (2 : R) := by
  change detector ((ContinuousCohomology.discreteTensorCoefficient A B).ρ s
    ((1 : R) ⊗ₜ[R] (1 : R))) = 2
  rw [ContinuousCohomology.discreteTensorCoefficient_action_tmul]
  change (TensorProduct.lid R R) ((sign s : R) ⊗ₜ[R] (1 : R)) = 2
  rw [sign_s]
  simp [smul_eq_mul]

example : detector
    ((ContinuousCohomology.discreteTensorCoefficientMap double (𝟙 B)).hom pure) =
      (2 : R) := by
  change detector ((ContinuousCohomology.discreteTensorCoefficientMap double (𝟙 B)).hom
    ((1 : R) ⊗ₜ[R] (1 : R))) = 2
  rw [ContinuousCohomology.discreteTensorCoefficientMap_tmul]
  change (TensorProduct.lid R R) ((2 : R) ⊗ₜ[R] (1 : R)) = 2
  simp [smul_eq_mul]

example : ((TopRep.toActionTopModFunc (k := R) (G := C)).obj T).IsContinuous :=
  ContinuousCohomology.discreteTensorCoefficient_action_isContinuous A B
    action_continuous_A action_continuous_B

example : ((TopRep.forgetToRep (k := R) (G := C)).obj A).ρ s (1 : R) = (2 : R) := by
  change sign s * 1 = 2
  rw [sign_s, mul_one]

example : IsOpen {g : C | A.ρ g (1 : R) = 1} :=
  TopRep.isOpen_fixedBy_of_action_isContinuous action_continuous_A (1 : R)

example (U : OpenNormalSubgroup C) :
    ∃ V : OpenNormalSubgroup C, V ≤ U ∧
      ∀ (v : V) (x : A), x ∈ ({1} : Finset A) → A.ρ (v : C) x = x :=
  TopRep.exists_openNormal_le_fix_finset_of_action_isContinuous
    action_continuous_A U ({1} : Finset A)

example : CategoryTheory.Limits.IsZero
    (continuousCohomology 3 A.coind₁) :=
  ContinuousCohomology.isZero_coind₁_succ.{0, 0, 0} A 2

example : Function.Surjective
    (ContinuousCohomology.π.{0, 0, 0} A.coind₁ 3) :=
  ContinuousCohomology.π_surjective_succ.{0, 0, 0} A.coind₁ 2

example (z : ContinuousCohomology.cocycles.{0, 0, 0} A.coind₁ 3) :
    ContinuousCohomology.π.{0, 0, 0} A.coind₁ 3 z = 0 ↔
      ∃ b : (TopRep.homogeneousCochains.{0, 0, 0} A.coind₁).X 2,
        ((TopRep.homogeneousCochains.{0, 0, 0} A.coind₁).iCycles 3).hom z =
          ((TopRep.homogeneousCochains.{0, 0, 0} A.coind₁).d 2 3).hom b :=
  ContinuousCohomology.π_eq_zero_iff_exists_boundary_succ.{0, 0, 0} A.coind₁ 2 z

end ContinuousTensorCoinductionTests
