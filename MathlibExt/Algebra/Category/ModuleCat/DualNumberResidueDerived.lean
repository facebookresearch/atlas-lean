/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.DualNumberCoefficient
public import MathlibExt.Algebra.Category.ModuleCat.DualNumberSignedResolution
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Ordinary right-derived coefficients of the dual-number residue module

The original quotient module `k` has zero epsilon action. Its actual
signed coinduced injective resolution becomes a zero-differential complex
under the epsilon-fixed coefficient functor. Native injective-resolution
comparison therefore computes every natural right-derived degree as `k`.
The comparison retains the original native unit formula.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace ModuleCat.DualNumberCoinduction

variable (k : Type u) [Field k]

abbrev Residue : ModuleCat.{u} (Ring k) := CoefficientObject.{u, 0} k

def residueForgetEquiv : (forget.{u, 0} k).obj (Residue k) ≃ₗ[k] k where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    change coefficientMap k (scalarMap k a) * x = a * x
    rw [coefficientMap_scalarMap]

theorem residue_epsilonLinear_zero : epsilonLinear k (Residue k) = 0 := by
  apply LinearMap.ext
  intro x
  change coefficientMap k (epsilon k) * x = 0
  rw [coefficientMap_epsilon, zero_mul]

def residueResolution : InjectiveResolution (Residue k) :=
  signedInjectiveResolution.{u, 0} k (Residue k)

def residueCellEquiv :
    (fixedFunctor.{u, 0} k).obj ((coinduction.{u, 0} k).obj (Residue k)) ≃ₗ[k] k :=
  fixedCoinducedEquiv k ((forget k).obj (Residue k)) ≪≫ₗ residueForgetEquiv k

/-- The actual signed resolution map is killed by the coefficient
functor because the original residue epsilon action is zero. -/
theorem fixed_residue_scaled_zero (s : k) :
    (fixedFunctor k).map (scaledPeriodicDifferential k (Residue k) s) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (fixedCoinducedEquiv k ((forget k).obj (Residue k))).injective
  rw [fixedCoinducedEquiv_scaledPeriodicDifferential, map_zero]
  simp only [residue_epsilonLinear_zero, LinearMap.zero_apply, smul_zero]

def mappedResidueResolution : CochainComplex (ModuleCat.{u} k) ℕ :=
  ((fixedFunctor.{u, 0} k).mapHomologicalComplex (.up ℕ)).obj (residueResolution k).cocomplex

def residueZeroComplex : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (fun _ => ModuleCat.of k k) (fun _ => 0) (fun _ => by simp)

@[simp]
theorem residueZeroComplex_d_succ (n : ℕ) :
    (residueZeroComplex k).d n (n + 1) = 0 := CochainComplex.of_d _ _ n

/-- The actual mapped resolution is compared to the zero-differential
complex using its original fixed-coinduction coordinate in every degree. -/
def mappedResidueResolutionIso : mappedResidueResolution k ≅ residueZeroComplex k :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => (residueCellEquiv k).toModuleIso)
    (fun i j hij => by
      change i + 1 = j at hij
      subst j
      change (residueCellEquiv k).toModuleIso.hom ≫ (residueZeroComplex k).d i (i + 1) =
        (fixedFunctor k).map
          (scaledPeriodicDifferential k (Residue k) (resolutionSign k i)) ≫
            (residueCellEquiv k).toModuleIso.hom
      rw [residueZeroComplex_d_succ, fixed_residue_scaled_zero, comp_zero, zero_comp])

def residueZeroHomologyIso (n : ℕ) :
    (residueZeroComplex k).homology n ≅ ModuleCat.of k k :=
  (ShortComplex.LeftHomologyData.ofZeros ((residueZeroComplex k).sc n)
    (by simp [HomologicalComplex.sc, HomologicalComplex.shortComplexFunctor,
      HomologicalComplex.shortComplexFunctor', residueZeroComplex, CochainComplex.of.d])
    (by simp [HomologicalComplex.sc, HomologicalComplex.shortComplexFunctor,
      HomologicalComplex.shortComplexFunctor', residueZeroComplex, CochainComplex.of.d])).homologyIso

/-- Every ordinary right-derived degree is computed from the actual
signed injective resolution and the actual coefficient comparison. -/
def residueRightDerivedIso (n : ℕ) :
    ((fixedFunctor.{u, 0} k).rightDerived n).obj (Residue k) ≅ ModuleCat.of k k :=
  (residueResolution k).isoRightDerivedObj (fixedFunctor k) n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℕ) n).
      mapIso (mappedResidueResolutionIso k) ≪≫ residueZeroHomologyIso k n

/-- The coefficient family does not satisfy any finite vanishing bound. -/
theorem residueRightDerived_not_isZero (n : ℕ) :
    ¬ IsZero (((fixedFunctor.{u, 0} k).rightDerived n).obj (Residue k)) := by
  intro h
  have hk : IsZero (ModuleCat.of k k) := IsZero.of_iso h (residueRightDerivedIso k n)
  have he : (𝟙 (ModuleCat.of k k)) = 0 := (IsZero.iff_id_eq_zero _).mp hk
  exact one_ne_zero (congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f 1) he)

/-- The comparison keeps the native unit of the SAME chosen resolution;
its coefficient normalization is not replaced by an expected outcome. -/
theorem residueRightDerivedZero_unit_formula :
    (fixedFunctor k).toRightDerivedZero.app (Residue k) ≫ (residueRightDerivedIso k 0).hom =
      (residueResolution k).toRightDerivedZero' (fixedFunctor k) ≫
        (CochainComplex.isoHomologyπ₀ (mappedResidueResolution k)).hom ≫
          ((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℕ) 0).
            mapIso (mappedResidueResolutionIso k)).hom ≫ (residueZeroHomologyIso k 0).hom := by
  rw [(residueResolution k).toRightDerivedZero_eq (fixedFunctor k)]
  simp only [residueRightDerivedIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]

end ModuleCat.DualNumberCoinduction
