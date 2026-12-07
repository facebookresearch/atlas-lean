/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.DerivedCoefficientNaturality
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricNormalizationHomology

/-!
# Normalized coefficients and the derived enveloping model

For a commutative ground-projective algebra, the canonical normalization homotopy
equivalence followed by the projective bar comparison identifies normalized
Hochschild homology with derived enveloping tensor. Coefficients are arbitrary
symmetric modules. Semilinear algebra/coefficient maps commute with this
identification, using the existing normalization section naturality.

The ground ring, both algebras and both coefficient modules have independent
universes. All maps between the two derived models use the same common-height
coefficient lift as the original normalization change maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v v' w w' z

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- The derived enveloping tensor object of a symmetric coefficient module,
with its opposite action supplied by the existing commuting-action constructor. -/
def symmetricDerivedCoefficientObject (n : ℕ) : ModuleCat.{max u v w} k := by
  letI := Module.oppositeOfCommutingAction A M
  letI := Module.oppositeOfCommutingAction_actionsComm A M
  letI := Module.oppositeOfCommutingAction_smulComm A M (R := k)
  letI := Module.oppositeOfCommutingAction_isScalarTower A M (R := k)
  exact AdjacentBar.derivedCoefficientObject k A M n

variable [Module.Projective k A]

/-- The existing projective bar comparison identifies symmetric Hochschild
homology with the derived enveloping coefficient object. -/
def symmetricHochschildDerivedIso (n : ℕ) :
    (chainComplex k A M).homology n ≅ symmetricDerivedCoefficientObject k A M n := by
  letI := Module.oppositeOfCommutingAction A M
  letI := Module.oppositeOfCommutingAction_actionsComm A M
  letI := Module.oppositeOfCommutingAction_smulComm A M (R := k)
  letI := Module.oppositeOfCommutingAction_isScalarTower A M (R := k)
  exact AdjacentBar.coefficientHochschildHomologyIsoDerived k A M n

/-- The canonical normalization section and projective bar comparison give the
normalized-to-derived isomorphism without a flatness hypothesis on coefficients. -/
def normalizedHochschildDerivedIso (n : ℕ) :
    (normalizedChainComplex k A M).homology n ≅
      symmetricDerivedCoefficientObject k A M n :=
  ((normalizationHomotopyEquiv k A M).toHomologyIso n).symm ≪≫
    symmetricHochschildDerivedIso k A M n

/-- The forward normalized-to-derived map uses the actual normalization section. -/
theorem normalizedHochschildDerivedIso_hom (n : ℕ) :
    (normalizedHochschildDerivedIso k A M n).hom =
      HomologicalComplex.homologyMap (normalizationHomotopyEquiv k A M).inv n ≫
        (symmetricHochschildDerivedIso k A M n).hom := rfl

/-- Factorwise normalization followed by the normalized-derived comparison
equals the original bar-derived comparison. -/
theorem normalizationProjection_derived (n : ℕ) :
    HomologicalComplex.homologyMap (normalizationProjection k A M) n ≫
        (normalizedHochschildDerivedIso k A M n).hom =
      (symmetricHochschildDerivedIso k A M n).hom := by
  let e := (normalizationHomotopyEquiv k A M).toHomologyIso n
  have he : e.hom = HomologicalComplex.homologyMap (normalizationProjection k A M) n := by
    rw [show e.hom = HomologicalComplex.homologyMap
      (normalizationHomotopyEquiv k A M).hom n from rfl,
      normalizationHomotopyEquiv_hom]
  rw [normalizedHochschildDerivedIso_hom, ← he]
  exact e.hom_inv_id_assoc _

variable {A M}
  {B : Type v'} [CommRing B] [Algebra k B]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N]
  [SMulCommClass k B N] [IsScalarTower k B N] [Module.Projective k B]
  (g : A →ₐ[k] B) (f : M →ₛₗ[g.toRingHom] N)

local notation "MH" => ULift.{max u v v' w w' z} M
local notation "NH" => ULift.{max u v v' w w' z} N
local notation "f₀" => semilinearCoefficientGroundMap g f
local notation "hf₀" => semilinearCoefficientGroundMap_smul g f

/-- The actual semilinear Hochschild change gives a map of the two derived
enveloping models after the common-height lift and the earned bar comparisons. -/
def symmetricDerivedCoefficientBaseChangeAt (n : ℕ) :
    symmetricDerivedCoefficientObject k A MH n ⟶
      symmetricDerivedCoefficientObject k B NH n :=
  (symmetricHochschildDerivedIso k A MH n).inv ≫
    HomologicalComplex.homologyMap
      (coefficientChainMapAt.{u, v, v', w, w', z} g f₀ hf₀) n ≫
      (symmetricHochschildDerivedIso k B NH n).hom

/-- The normalized semilinear change computes the same derived map as the raw
semilinear change. The equality uses the existing canonical section naturality. -/
theorem normalizedHochschildDerivedIso_baseChangeAt (n : ℕ) :
    (normalizedHochschildDerivedIso k A MH n).hom ≫
        symmetricDerivedCoefficientBaseChangeAt.{u, v, v', w, w', z} k g f n =
      HomologicalComplex.homologyMap
          (normalizedCoefficientMapAt.{u, v, v', w, w', z} g f₀ hf₀) n ≫
        (normalizedHochschildDerivedIso k B NH n).hom := by
  rw [normalizedHochschildDerivedIso_hom, symmetricDerivedCoefficientBaseChangeAt,
    normalizedHochschildDerivedIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h := congrArg (fun a => HomologicalComplex.homologyMap a n)
    (normalizationInverse_coefficientMapAt.{u, v, v', w, w', z} g f₀ hf₀)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact congrArg (fun a => a ≫ (symmetricHochschildDerivedIso k B NH n).hom) h.symm

/-- Conjugating the existing normalized change by its normalized-derived
comparisons gives exactly the actual derived coefficient base-change map. -/
theorem symmetricDerivedCoefficientBaseChangeAt_eq_normalized (n : ℕ) :
    symmetricDerivedCoefficientBaseChangeAt.{u, v, v', w, w', z} k g f n =
      (normalizedHochschildDerivedIso k A MH n).inv ≫
        HomologicalComplex.homologyMap
          (normalizedCoefficientMapAt.{u, v, v', w, w', z} g f₀ hf₀) n ≫
        (normalizedHochschildDerivedIso k B NH n).hom := by
  have h := normalizedHochschildDerivedIso_baseChangeAt.{u, v, v', w, w', z} k g f n
  have h' := congrArg (fun a => (normalizedHochschildDerivedIso k A MH n).inv ≫ a) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h'

/-- The derived image of a normalized class is zero precisely when the class
itself is zero. Thus normalization's existing boundary criterion also detects
zero classes in the earned derived enveloping model. -/
theorem normalizedHochschildDerivedIso_eq_zero_iff (n : ℕ)
    (x : (normalizedChainComplex k A M).homology n) :
    (normalizedHochschildDerivedIso k A M n).hom.hom x = 0 ↔ x = 0 := by
  exact (normalizedHochschildDerivedIso k A M n).toLinearEquiv.map_eq_zero_iff

end ModuleCat.Algebra.Hochschild.Symmetric
