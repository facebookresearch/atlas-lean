/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.GeneralCartanIdentity

/-!
# The actual normalized higher Cartan operator

The full tensor quotient A/(k·1) in every original factor tracks unit
tails. Signed powers and the coefficient derivative commute with this
quotient. The upward operator ends in unit insertion, so its actual
normalized component is constructed from that full quotient.

The native B-image has a unit factor and the E-image has a unit head.
These facts prove the all-degree normalized E/B commutator without
assuming a Cartan identity or constructing a second Hochschild engine.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan.FullNormalization

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
local notation "W" => NonUnital.chainLevel k A A
local notation "Q" => ModuleCat.Algebra.Hochschild.quotientCarrier k A
local notation "q" => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ

/-- The actual quotient of every original tensor factor, including the coefficient head. -/
def fullProjection (n : ℕ) : W n →ₗ[k] TensorPower k (n + 1) Q :=
  (PiTensorProduct.map (fun _ : Fin (n + 1) => q)).comp
    (TensorPower.consEquiv k A n).toLinearMap

/-- The full quotient is the coefficient quotient after the existing ordinary normalization. -/
def afterNormalization (n : ℕ) :
    (Symmetric.normalizedChainComplex k A A).X n →ₗ[k] TensorPower k (n + 1) Q :=
  (TensorPower.consEquiv k Q n).toLinearMap.comp (TensorProduct.map q LinearMap.id)

/-- Native unit insertion in the coefficient of the target normalized term. -/
def unitHead (n : ℕ) : TensorPower k (n + 1) Q →ₗ[k]
    (Symmetric.normalizedChainComplex k A A).X (n + 1) :=
  TensorProduct.mk k A (TensorPower k (n + 1) Q) 1

/-- The full quotient retains all represented original factors. -/
theorem fullProjection_word (n : ℕ) (m : A) (a : Fin n → A) :
    fullProjection k A n (word k A n m a) =
      PiTensorProduct.tprod k (Fin.cons (q m) (fun i => q (a i))) := by
  simp only [fullProjection, LinearMap.comp_apply, TensorPower.consEquiv_tmul,
    PiTensorProduct.map_tprod]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- The full quotient factors through the actual ordinary normalization projection. -/
theorem projection_factorization (n : ℕ) :
    (afterNormalization k A n).comp (normalization k A n).hom = fullProjection k A n := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [LinearMap.comp_apply, normalization_word, afterNormalization,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorPower.consEquiv_tmul, fullProjection_word]

/-- The actual ordinary projection of front-unit insertion factors through the full source quotient. -/
theorem insertion_projection (n : ℕ) :
    (normalization k A (n + 1)).hom.comp (NonUnital.extraDegeneracy k A n).hom =
      (unitHead k A n).comp (fullProjection k A n) := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [LinearMap.comp_apply, NonUnital.extraDegeneracy,
    NonUnital.extraDegeneracyWith_tprod, normalization_word, fullProjection_word, unitHead]
  rfl

private theorem quotient_one : q 1 = 0 := by
  apply Submodule.Quotient.eq_zero_iff_mem.mpr
  exact Submodule.subset_span (by simp)

/-- A full quotient kills the actual inserted unit head. -/
theorem fullProjection_insertion (n : ℕ) :
    (fullProjection k A (n + 1)).comp (NonUnital.extraDegeneracy k A n).hom = 0 := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [LinearMap.comp_apply, NonUnital.extraDegeneracy,
    NonUnital.extraDegeneracyWith_tprod, fullProjection_word]
  exact (PiTensorProduct.tprod k).map_coord_zero 0 (quotient_one k A)

/-- The signed cyclic residue action on the full quotient tensor is the existing tensor action. -/
def quotientPower (n : ℕ) (j : ℤ) : Module.End k (TensorPower k (n + 1) Q) :=
  TensorPower.cyclicRepresentation k Q n (Multiplicative.ofAdd (j : ZMod (n + 1)))

/-- The existing cyclic norm on full quotient tensors. -/
def quotientNorm (n : ℕ) : Module.End k (TensorPower k (n + 1) Q) :=
  TensorPower.norm k Q n

/-- Applying the full quotient intertwines the native signed cyclic residue actions. -/
theorem fullProjection_power (n : ℕ) (j : ℤ) :
    (fullProjection k A n).comp (NonUnital.cyclicPowerMap k A n j).hom =
      (quotientPower k A n j).comp (fullProjection k A n) := by
  apply LinearMap.ext
  intro x
  have h := TensorPower.consCyclicRepresentation_natural q n
    (Multiplicative.ofAdd (j : ZMod (n + 1))) x
  have h' := congrArg (TensorPower.consEquiv k Q n) h
  simpa only [TensorPower.consLevelMap_coordinates, TensorPower.consCyclicRepresentation_coordinates,
    fullProjection, LinearMap.comp_apply, NonUnital.cyclicPowerMap, quotientPower] using h'

/-- The full quotient intertwines the native finite cyclic norms. -/
theorem fullProjection_norm (n : ℕ) :
    (fullProjection k A n).comp (NonUnital.normMap k A n).hom =
      (quotientNorm k A n).comp (fullProjection k A n) := by
  apply LinearMap.ext
  intro x
  have h := TensorPower.consNorm_natural q n x
  have h' := congrArg (TensorPower.consEquiv k Q n) h
  simpa only [TensorPower.consLevelMap_coordinates, TensorPower.consNorm_coordinates,
    fullProjection, LinearMap.comp_apply, NonUnital.normMap, quotientNorm] using h'

/-- The coefficient derivative on full quotient tensors differentiates position zero. -/
def quotientHead (D : Derivation k A A) (n : ℕ) : Module.End k (TensorPower k (n + 1) Q) :=
  TensorDerivation.partial (quotientDerivative k A D) (n + 1) 0

/-- The actual coefficient derivative descends because D kills the scalar-unit submodule. -/
theorem fullProjection_head (D : Derivation k A A) (n : ℕ) :
    (fullProjection k A n).comp (headDerivative k A D n).hom =
      (quotientHead k A D n).comp (fullProjection k A n) := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [LinearMap.comp_apply, headDerivative_tprod, fullProjection_word,
    quotientHead, TensorDerivation.partial_tprod, quotientDerivative_mkQ]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The actual finite transgression on full quotient tensors. -/
def quotientTransgression (D : Derivation k A A) (n : ℕ) :
    Module.End k (TensorPower k (n + 1) Q) :=
  ∑ z : HomotopyTriangle n, (quotientPower k A n (z.2.val : ℤ)).comp
    ((quotientHead k A D n).comp
      (quotientPower k A n (-((z.1.val + 1 : ℕ) : ℤ))))

/-- The full quotient intertwines every actual transgression term and hence the full finite sum. -/
theorem fullProjection_transgression (D : Derivation k A A) (n : ℕ) :
    (fullProjection k A n).comp (transgression k A D n).hom =
      (quotientTransgression k A D n).comp (fullProjection k A n) := by
  simp only [transgression, ModuleCat.hom_sum, LinearMap.comp_sum,
    quotientTransgression, LinearMap.sum_comp]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [transgressionTerm, ModuleCat.hom_comp, LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc, fullProjection_power, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, fullProjection_head, LinearMap.comp_assoc,
    fullProjection_power]
  rfl

/-- The general normalized upward operator is constructed from the actual full quotient. -/
def normalizedHigherHomotopy (D : Derivation k A A) (n : ℕ) :
    (Symmetric.normalizedChainComplex k A A).X n ⟶
      (Symmetric.normalizedChainComplex k A A).X (n + 1) :=
  ModuleCat.ofHom
    (-((unitHead k A n).comp
      ((quotientTransgression k A D n).comp (afterNormalization k A n))))

/-- The normalized higher E is the actual descent of the general raw cyclic-window operator. -/
@[reassoc]
theorem normalization_higherHomotopy (D : Derivation k A A) (n : ℕ) :
    normalization k A n ≫ normalizedHigherHomotopy k A D n =
      higherHomotopy k A D n ≫ normalization k A (n + 1) := by
  apply ModuleCat.hom_ext
  simp only [normalizedHigherHomotopy, ModuleCat.hom_comp, ModuleCat.hom_neg,
    higherHomotopy, LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.comp_assoc]
  rw [projection_factorization, insertion_projection, fullProjection_transgression]
  rfl

/-- The projected raw higher E factors through the full source quotient. -/
theorem higher_projection_factorization (D : Derivation k A A) (n : ℕ) :
    (normalization k A (n + 1)).hom.comp (higherHomotopy k A D n).hom =
      -((unitHead k A n).comp
        ((quotientTransgression k A D n).comp (fullProjection k A n))) := by
  simp only [higherHomotopy, ModuleCat.hom_neg, ModuleCat.hom_comp,
    LinearMap.comp_neg, LinearMap.comp_assoc]
  rw [insertion_projection, fullProjection_transgression]

/-- The actual normalized B component is formed from the existing quotient norm and unit insertion. -/
def normalizedBoundaryB (n : ℕ) :
    (Symmetric.normalizedChainComplex k A A).X n ⟶
      (Symmetric.normalizedChainComplex k A A).X (n + 1) :=
  ModuleCat.ofHom ((unitHead k A n).comp ((quotientNorm k A n).comp (afterNormalization k A n)))

/-- The ordinary projection of the native B has its actual full-quotient norm factorization. -/
theorem B_projection_factorization (n : ℕ) :
    (normalization k A (n + 1)).hom.comp (NonUnital.connesBoundary k A n).hom =
      (unitHead k A n).comp ((quotientNorm k A n).comp (fullProjection k A n)) := by
  have hrot := congrArg ModuleCat.Hom.hom (UnitInsertion.rotation_normalization k A n)
  rw [NonUnital.connesBoundary_eq]
  simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id,
    LinearMap.comp_assoc, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.id_comp]
  rw [hrot, LinearMap.zero_comp, sub_zero, insertion_projection, fullProjection_norm]
  rfl

/-- The normalized B component is the actual descent of the canonical raw B operator. -/
@[reassoc]
theorem normalization_B (n : ℕ) :
    normalization k A n ≫ normalizedBoundaryB k A n =
      NonUnital.connesBoundary k A n ≫ normalization k A (n + 1) := by
  apply ModuleCat.hom_ext
  simp only [normalizedBoundaryB, ModuleCat.hom_comp, LinearMap.comp_assoc]
  rw [projection_factorization, B_projection_factorization]

/-- A full quotient kills every actual B-image, including its rotated-unit term. -/
theorem fullProjection_B (n : ℕ) :
    (fullProjection k A (n + 1)).comp (NonUnital.connesBoundary k A n).hom = 0 := by
  rw [NonUnital.connesBoundary_eq]
  simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id,
    LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc, LinearMap.id_comp]
  rw [fullProjection_insertion, LinearMap.zero_comp]
  rw [← NonUnital.cyclicPowerMap_one, ← LinearMap.comp_assoc, fullProjection_power,
    LinearMap.comp_assoc, fullProjection_insertion]
  simp only [LinearMap.comp_zero, LinearMap.zero_comp, sub_zero]

/-- Every actual higher E image has a unit head, hence vanishes under the full target quotient. -/
theorem fullProjection_higher (D : Derivation k A A) (n : ℕ) :
    (fullProjection k A (n + 1)).comp (higherHomotopy k A D n).hom = 0 := by
  simp only [higherHomotopy, ModuleCat.hom_neg, ModuleCat.hom_comp,
    LinearMap.comp_neg, LinearMap.comp_assoc]
  rw [fullProjection_insertion]
  simp only [LinearMap.zero_comp, neg_zero]

/-- The actual E after B vanishes after ordinary normalization in every degree. -/
@[reassoc]
theorem B_higher_normalization (D : Derivation k A A) (n : ℕ) :
    NonUnital.connesBoundary k A n ≫ higherHomotopy k A D (n + 1) ≫
      normalization k A (n + 2) = 0 := by
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_comp, LinearMap.comp_assoc]
  rw [higher_projection_factorization, LinearMap.neg_comp,
    LinearMap.comp_assoc, fullProjection_B]
  simp only [LinearMap.comp_zero, neg_zero, ModuleCat.hom_zero]

/-- The actual B after E vanishes after ordinary normalization in every degree. -/
@[reassoc]
theorem higher_B_normalization (D : Derivation k A A) (n : ℕ) :
    higherHomotopy k A D n ≫ NonUnital.connesBoundary k A (n + 1) ≫
      normalization k A (n + 2) = 0 := by
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_comp, LinearMap.comp_assoc]
  rw [B_projection_factorization, LinearMap.comp_assoc, fullProjection_higher]
  simp only [LinearMap.comp_zero, ModuleCat.hom_zero]

/-- The full normalized higher-E/B graded commutator vanishes in every degree. -/
theorem normalized_higher_B (D : Derivation k A A) (n : ℕ) :
    normalizedBoundaryB k A n ≫ normalizedHigherHomotopy k A D (n + 1) +
      normalizedHigherHomotopy k A D n ≫ normalizedBoundaryB k A (n + 1) = 0 := by
  apply (cancel_epi (normalization k A n)).1
  rw [comp_add, ← Category.assoc, normalization_B, Category.assoc,
    normalization_higherHomotopy, ← Category.assoc,
    ← Category.assoc, normalization_higherHomotopy, Category.assoc, normalization_B]
  rw [B_higher_normalization, higher_B_normalization]
  simp only [add_zero, CategoryTheory.Limits.comp_zero]

end ModuleCat.Algebra.Hochschild.Cartan.FullNormalization
