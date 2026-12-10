/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CountableRoos.FiniteQuotientCoordinates
public import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# The actual finite-tail H¹ tower and native Milnor comparison

Native finite quotient maps are transported only through their actual
homology and matrix charts. Their transition naturality gives a natural
isomorphism with the original power-range quotient tower. The original
chosen cohomology-limit comparison is then identified by its actual native
limit projections. No inverse-limit preservation or desired infinity
comparison is taken as a premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open LinearMap.CountableRoos

universe u v

namespace ModuleCat.CountableRoos.Realization

variable {k : Type u} [CommRing k]

/-- Exact countable module products retain an independent module-carrier
universe. The proof reuses the native faithful forgetful functor argument. -/
def moduleCountableExactProducts : CountableAB4Star (ModuleCat.{v} k) where
  ofShape α _ := HasExactLimitsOfShape.domain_of_functor (Discrete α)
    (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})

attribute [local instance] moduleCountableExactProducts

variable [CharP k 2] {V : Type v} [AddCommGroup V] [Module k V]

def nativeFiniteLengthIso (ρ : V →ₗ[k] V) (n : ℕ) :
    ((K ρ).dualResolutionFiniteQuotientTower 1).obj (Opposite.op n) ≅
      actualFiniteQuotient ρ n :=
  eqToIso (by
    change (K ρ).dualResolutionFiniteTailQuotient 1 (1 + (n : ℤ)) (by omega) =
      (K ρ).dualResolutionFiniteTailQuotient 1 ((n + 1 : ℕ) : ℤ) (by omega)
    have h : 1 + (n : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
    rw [h])

def nativeFiniteProjection (ρ : V →ₗ[k] V) (n : ℕ) :=
  ((K ρ).dualResolutionFiniteQuotientCone 1).π.app (Opposite.op n)

@[reassoc]
theorem nativeFiniteProjection_to_actual (ρ : V →ₗ[k] V) (n : ℕ) :
    nativeFiniteProjection ρ n ≫ (nativeFiniteLengthIso ρ n).hom = actualFiniteProjection ρ n := by
  simp only [nativeFiniteProjection, HomologicalComplex₂.dualResolutionFiniteQuotientCone_π,
    nativeFiniteLengthIso, actualFiniteProjection, actualFiniteQuotient,
    HomologicalComplex₂.dualResolutionFiniteQuotientTower, Nat.cast_add, Nat.cast_one,
    add_comm, add_left_comm, add_assoc, eqToIso_refl, Iso.refl_hom, Category.comp_id]

def nativeFiniteHomologyOneIso (ρ : V →ₗ[k] V) (n : ℕ) :
    ((K ρ).dualResolutionFiniteQuotientCohomologyTower 1 1).obj (Opposite.op n) ≅
      ModuleCat.of k (FiniteQuotient ρ n) :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (.up ℤ) 1).mapIso
    (nativeFiniteLengthIso ρ n) ≪≫ actualFiniteHomologyOneIso ρ n

/-- The original native quotient-cone map retains the original finite
completion projection on H¹, under the earned homology charts. -/
@[reassoc]
theorem nativeFiniteHomologyOneIso_projection (ρ : V →ₗ[k] V) (n : ℕ) :
    HomologicalComplex.homologyMap (nativeFiniteProjection ρ n) 1 ≫
        (nativeFiniteHomologyOneIso ρ n).hom =
      (firstTailHomologyOneIso ρ).hom ≫ ModuleCat.ofHom (finiteProjection ρ n) := by
  change HomologicalComplex.homologyMap (nativeFiniteProjection ρ n) 1 ≫
    (HomologicalComplex.homologyMap (nativeFiniteLengthIso ρ n).hom 1 ≫
      (actualFiniteHomologyOneIso ρ n).hom) = _
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    nativeFiniteProjection_to_actual, actualFiniteHomologyOneIso_naturality]

theorem finiteProjection_surjective (ρ : V →ₗ[k] V) (n : ℕ) :
    Function.Surjective (finiteProjection ρ n) := by
  intro q
  obtain ⟨x, rfl⟩ := (powerRange ρ (n + 1)).mkQ_surjective q
  exact ⟨boundary ρ x, finiteProjection_boundary ρ n x⟩

theorem nativeFiniteHomologyProjection_epi (ρ : V →ₗ[k] V) (n : ℕ) :
    Epi (HomologicalComplex.homologyMap (nativeFiniteProjection ρ n) 1) := by
  letI : Epi (ModuleCat.ofHom (finiteProjection ρ n)) :=
    (ModuleCat.epi_iff_surjective _).mpr (finiteProjection_surjective ρ n)
  have heq : HomologicalComplex.homologyMap (nativeFiniteProjection ρ n) 1 =
      (firstTailHomologyOneIso ρ).hom ≫ ModuleCat.ofHom (finiteProjection ρ n) ≫
        (nativeFiniteHomologyOneIso ρ n).inv := by
    have h := congrArg (fun f => f ≫ (nativeFiniteHomologyOneIso ρ n).inv)
      (nativeFiniteHomologyOneIso_projection ρ n)
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  rw [heq]
  infer_instance

@[reassoc]
theorem nativeFiniteHomologyProjection_step (ρ : V →ₗ[k] V) (n : ℕ) :
    HomologicalComplex.homologyMap (nativeFiniteProjection ρ (n + 1)) 1 ≫
      ((K ρ).dualResolutionFiniteQuotientCohomologyTower 1 1).map
        (homOfLE (Nat.le_succ n)).op =
      HomologicalComplex.homologyMap (nativeFiniteProjection ρ n) 1 := by
  change HomologicalComplex.homologyMap (nativeFiniteProjection ρ (n + 1)) 1 ≫
    HomologicalComplex.homologyMap
      (((K ρ).dualResolutionFiniteQuotientTower 1).map (homOfLE (Nat.le_succ n)).op) 1 = _
  rw [← HomologicalComplex.homologyMap_comp]
  congr 1
  exact ((K ρ).dualResolutionFiniteQuotientCone 1).w (homOfLE (Nat.le_succ n)).op

/-- Transition naturality is obtained from original quotient-cone
naturality and the proven epic finite H¹ projections. -/
@[reassoc]
theorem nativeFiniteHomologyOneIso_step (ρ : V →ₗ[k] V) (n : ℕ) :
    ((K ρ).dualResolutionFiniteQuotientCohomologyTower 1 1).map
        (homOfLE (Nat.le_succ n)).op ≫ (nativeFiniteHomologyOneIso ρ n).hom =
      (nativeFiniteHomologyOneIso ρ (n + 1)).hom ≫
        ModuleCat.ofHom (finiteTransition ρ n (n + 1) (Nat.le_succ n)) := by
  letI := nativeFiniteHomologyProjection_epi ρ (n + 1)
  apply (cancel_epi (HomologicalComplex.homologyMap (nativeFiniteProjection ρ (n + 1)) 1)).1
  rw [← Category.assoc, nativeFiniteHomologyProjection_step, nativeFiniteHomologyOneIso_projection]
  rw [← Category.assoc, nativeFiniteHomologyOneIso_projection, Category.assoc]
  congr 1
  exact ModuleCat.hom_ext (finiteProjection_step ρ n).symm

def nativeFiniteHomologyTowerMap (ρ : V →ₗ[k] V) :
    (K ρ).dualResolutionFiniteQuotientCohomologyTower 1 1 ⟶ finiteTower ρ :=
  NatTrans.ofOpSequence (fun n => (nativeFiniteHomologyOneIso ρ n).hom) (fun n => by
    simp only [finiteTower, Functor.ofOpSequence_map_homOfLE_succ]
    exact nativeFiniteHomologyOneIso_step ρ n)

/-- This is a natural isomorphism of the actual original finite H¹
tower, including all transition maps. -/
def actualFiniteHomologyTowerIso (ρ : V →ₗ[k] V) :
    (K ρ).dualResolutionFiniteQuotientCohomologyTower 1 1 ≅ finiteTower ρ :=
  NatIso.ofComponents (fun j => nativeFiniteHomologyOneIso ρ j.unop)
    (by intro i j f; exact (nativeFiniteHomologyTowerMap ρ).naturality f)

/-- The original native canonical/Milnor comparison matches the original
Roos completion by its actual quotient-cone limit projections. -/
@[reassoc]
theorem nativeMilnorComparison_matching (ρ : V →ₗ[k] V) :
    (K ρ).dualResolutionFiniteQuotientCohomologyLimitComparison 1 1 ≫
        (lim.mapIso (actualFiniteHomologyTowerIso ρ)).hom =
      (firstTailHomologyOneIso ρ).hom ≫ completion ρ := by
  apply limit.hom_ext
  intro j
  cases j with
  | op n =>
      change ((K ρ).dualResolutionFiniteQuotientCohomologyLimitComparison 1 1 ≫
        lim.map (actualFiniteHomologyTowerIso ρ).hom) ≫
          limit.π (finiteTower ρ) (Opposite.op n) = _
      rw [Category.assoc, limit.map_π]
      rw [← Category.assoc,
        HomologicalComplex₂.dualResolutionFiniteQuotientCohomologyLimitComparison_eq_milnor,
        HomologicalComplex₂.dualResolutionFiniteQuotientMilnorLimitMap_projection]
      rw [Category.assoc, completion_π]
      exact nativeFiniteHomologyOneIso_projection ρ n

end ModuleCat.CountableRoos.Realization
