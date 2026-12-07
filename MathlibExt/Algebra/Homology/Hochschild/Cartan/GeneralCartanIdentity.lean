/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.UnitInsertion
public import MathlibExt.Algebra.Homology.Hochschild.Cartan.NormalizedLie

/-!
# The all-degree Cartan identity and its two raw unit tails

The exact raw identity is eB+Be+Eb+bE=L_D+R_D. In positive degree,
R_D is the sum of the two terms that rotate an inserted unit:
-N s t e - e N s t.
The actual normalization kills both terms. The degree-zero endpoint
uses D(1)=0 and the retained Cartan equation.

No homotopy identity is a hypothesis or a structure field.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan.GeneralCartan

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
local notation "W" => NonUnital.chainLevel k A A

/-- The actual degreewise Cartan graded-commutator sum, including the connective endpoint. -/
def sum (D : Derivation k A A) : ∀ n : ℕ, W n ⟶ W n
  | 0 => NonUnital.connesBoundary k A 0 ≫ contraction k A D 0 +
      higherHomotopy k A D 0 ≫ (NonUnital.bComplex k A).d 1 0
  | n + 1 => NonUnital.connesBoundary k A (n + 1) ≫ contraction k A D (n + 1) +
      contraction k A D n ≫ NonUnital.connesBoundary k A n +
      higherHomotopy k A D (n + 1) ≫ (NonUnital.bComplex k A).d (n + 2) (n + 1) +
      (NonUnital.bComplex k A).d (n + 1) n ≫ higherHomotopy k A D n

/-- The exact raw correction consists of actual rotated-unit tails; the bottom term is zero. -/
def correction (D : Derivation k A A) : ∀ n : ℕ, W n ⟶ W n
  | 0 => 0
  | n + 1 =>
      -(NonUnital.normMap k A (n + 1) ≫ NonUnital.extraDegeneracy k A (n + 1) ≫
        NonUnital.cyclicMap k A (n + 2) ≫ contraction k A D (n + 1)) -
      (contraction k A D n ≫ NonUnital.normMap k A n ≫ NonUnital.extraDegeneracy k A n ≫
        NonUnital.cyclicMap k A (n + 1))

/-- Native B followed by contraction has the cyclic head sum and its actual rotated-unit correction. -/
theorem B_contraction (D : Derivation k A A) (n : ℕ) :
    NonUnital.connesBoundary k A n ≫ contraction k A D n =
      NonUnital.normMap k A n ≫ headDerivative k A D n -
        NonUnital.normMap k A n ≫ NonUnital.extraDegeneracy k A n ≫
          NonUnital.cyclicMap k A (n + 1) ≫ contraction k A D n := by
  rw [NonUnital.connesBoundary_eq]
  simp only [Category.assoc, sub_comp, comp_sub, Category.id_comp]
  rw [← Category.assoc, UnitInsertion.contraction_equation]
  rw [← Category.assoc, ← NonUnital.cyclicPowerMap_one,
    NonUnital.normMap_comp_cyclicPowerMap]
  simp only [Category.assoc]

/-- Contraction followed by native B retains the second raw correction term. -/
theorem contraction_B (D : Derivation k A A) (n : ℕ) :
    contraction k A D n ≫ NonUnital.connesBoundary k A n =
      contraction k A D n ≫ NonUnital.normMap k A n ≫ NonUnital.extraDegeneracy k A n -
        contraction k A D n ≫ NonUnital.normMap k A n ≫ NonUnital.extraDegeneracy k A n ≫
          NonUnital.cyclicMap k A (n + 1) := by
  rw [NonUnital.connesBoundary_eq]
  simp only [Category.assoc, comp_sub, Category.comp_id]

/-- The upward homotopy boundary is the Lie/head difference and the computed b-prime transgression. -/
theorem higher_boundary (D : Derivation k A A) (n : ℕ) :
    higherHomotopy k A D (n + 1) ≫ (NonUnital.bComplex k A).d (n + 2) (n + 1) =
      lieDerivative k A D (n + 1) - NonUnital.normMap k A (n + 1) ≫ headDerivative k A D (n + 1) +
        transgression k A D (n + 1) ≫ (NonUnital.bPrimeComplex k A).d (n + 1) n ≫
          NonUnital.extraDegeneracy k A n := by
  rw [higherHomotopy, neg_comp, Category.assoc, UnitInsertion.boundary_equation]
  rw [comp_sub, neg_sub, CyclicDerivatives.transgression_oneSubCycle]
  simp only [Category.assoc]
  abel

/-- The two homotopy/b terms combine by the earned norm-transfer coefficient equation. -/
theorem higher_boundary_pair (D : Derivation k A A) (n : ℕ) :
    higherHomotopy k A D (n + 1) ≫ (NonUnital.bComplex k A).d (n + 2) (n + 1) +
      (NonUnital.bComplex k A).d (n + 1) n ≫ higherHomotopy k A D n =
        lieDerivative k A D (n + 1) -
          NonUnital.normMap k A (n + 1) ≫ headDerivative k A D (n + 1) -
          contraction k A D n ≫ NonUnital.normMap k A n ≫ NonUnital.extraDegeneracy k A n := by
  rw [higher_boundary, higherHomotopy, comp_neg]
  have h := congrArg (fun f => f ≫ NonUnital.extraDegeneracy k A n)
    (TransgressionBoundary.identity k A D n)
  simp only [sub_comp, neg_comp, Category.assoc] at h
  simp only [Category.assoc]
  have h' := congrArg (fun f => lieDerivative k A D (n + 1) -
    NonUnital.normMap k A (n + 1) ≫ headDerivative k A D (n + 1) + f) h
  simpa only [sub_eq_add_neg, add_assoc] using h'

/-- The complete raw identity in every positive degree follows from native norm and b-prime identities. -/
theorem raw_identity_succ (D : Derivation k A A) (n : ℕ) :
    sum k A D (n + 1) = lieDerivative k A D (n + 1) + correction k A D (n + 1) := by
  dsimp only [sum, correction]
  have hpair := higher_boundary_pair k A D n
  have hB := B_contraction k A D (n + 1)
  have heB := contraction_B k A D n
  rw [hB, heB]
  calc
    _ = (NonUnital.normMap k A (n + 1) ≫ headDerivative k A D (n + 1) -
        NonUnital.normMap k A (n + 1) ≫ NonUnital.extraDegeneracy k A (n + 1) ≫
          NonUnital.cyclicMap k A (n + 2) ≫ contraction k A D (n + 1)) +
      (contraction k A D n ≫ NonUnital.normMap k A n ≫ NonUnital.extraDegeneracy k A n -
        contraction k A D n ≫ NonUnital.normMap k A n ≫ NonUnital.extraDegeneracy k A n ≫
          NonUnital.cyclicMap k A (n + 1)) +
      (higherHomotopy k A D (n + 1) ≫ (NonUnital.bComplex k A).d (n + 2) (n + 1) +
        (NonUnital.bComplex k A).d (n + 1) n ≫ higherHomotopy k A D n) := by abel
    _ = _ := by rw [hpair]; abel

/-- The degree-zero raw identity is the retained actual Cartan endpoint. -/
theorem raw_identity_zero (D : Derivation k A A) :
    sum k A D 0 = lieDerivative k A D 0 + correction k A D 0 := by
  simp only [sum, correction, higherHomotopy_zero, homotopyZero,
    CategoryTheory.Limits.zero_comp, cartan_zero, add_zero]

/-- The exact raw all-degree Cartan identity includes its explicit unit-tail correction. -/
theorem raw_identity (D : Derivation k A A) (n : ℕ) :
    sum k A D n = lieDerivative k A D n + correction k A D n := by
  cases n with
  | zero => exact raw_identity_zero k A D
  | succ n => exact raw_identity_succ k A D n

/-- Both actual raw correction terms vanish under the native normalization projection. -/
@[reassoc]
theorem correction_normalization (D : Derivation k A A) (n : ℕ) :
    correction k A D n ≫ normalization k A n = 0 := by
  cases n with
  | zero => simp only [correction, CategoryTheory.Limits.zero_comp]
  | succ n =>
      simp only [correction, sub_comp, neg_comp, Category.assoc]
      rw [UnitInsertion.rotation_contraction_normalization_succ,
        UnitInsertion.rotation_normalization]
      simp only [CategoryTheory.Limits.comp_zero, neg_zero, sub_zero]

/-- The general higher E operator satisfies the all-degree normalized Cartan homotopy identity. -/
@[reassoc]
theorem normalized_identity (D : Derivation k A A) (n : ℕ) :
    sum k A D n ≫ normalization k A n =
      lieDerivative k A D n ≫ normalization k A n := by
  rw [raw_identity, add_comp, correction_normalization, add_zero]

/-- The normalized identity has the uniquely earned normalized Lie derivative as its target action. -/
@[reassoc]
theorem normalized_identity_lie (D : Derivation k A A) (n : ℕ) :
    sum k A D n ≫ normalization k A n =
      normalization k A n ≫ normalizedLieDerivative k A D n := by
  rw [normalized_identity, normalization_lieDerivative]

end ModuleCat.Algebra.Hochschild.Cartan.GeneralCartan
