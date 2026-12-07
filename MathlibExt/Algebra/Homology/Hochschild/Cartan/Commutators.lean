/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.Operators
public import MathlibExt.Algebra.Homology.Hochschild.Cartan.TensorCommutators
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Lie derivative and contraction commutators

The Lie derivative commutator with a coefficient-head operator is the
head operator of the derivation bracket. Its tail contributions cancel
because the head and tail tensor maps commute. Compatibility with the
canonical rotation and first face then gives
[L_D,e_E]=e_[D,E] in every contraction degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- The actual tensor-factor Lie derivative preserves the native derivation bracket in every degree. -/
theorem lieDerivative_commutator (D E : Derivation k A A) (n : ℕ) :
    lieDerivative k A E n ≫ lieDerivative k A D n -
      lieDerivative k A D n ≫ lieDerivative k A E n = lieDerivative k A ⁅D, E⁆ n := by
  apply ModuleCat.hom_ext
  change (TensorDerivation.level D.toLinearMap n).comp (TensorDerivation.level E.toLinearMap n) -
      (TensorDerivation.level E.toLinearMap n).comp (TensorDerivation.level D.toLinearMap n) =
        TensorDerivation.level (D.toLinearMap.comp E.toLinearMap - E.toLinearMap.comp D.toLinearMap) n
  exact TensorDerivation.level_commutator D.toLinearMap E.toLinearMap n

/-- The head/Lie commutator is the coefficient-head operator of the native derivation bracket. -/
theorem lieDerivative_head_commutator (D E : Derivation k A A) (n : ℕ) :
    headDerivative k A E n ≫ lieDerivative k A D n -
      lieDerivative k A D n ≫ headDerivative k A E n =
        headDerivative k A ⁅D, E⁆ n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [ModuleCat.hom_sub, ModuleCat.hom_comp, LinearMap.sub_apply, LinearMap.comp_apply,
    headDerivative_tprod, lieDerivative_tprod, map_add, map_sum, Derivation.commutator_apply]
  simp only [word, TensorProduct.sub_tmul]
  abel

/-- The contraction commutator has the original degree and native derivation bracket. -/
theorem lieDerivative_contraction_commutator (D E : Derivation k A A) (n : ℕ) :
    contraction k A E n ≫ lieDerivative k A D n -
      lieDerivative k A D (n + 1) ≫ contraction k A E n =
        contraction k A ⁅D, E⁆ n := by
  have h : (NonUnital.cyclicMap k A (n + 1) ≫ headDerivative k A E (n + 1) ≫
        NonUnital.regularFace k A n 0) ≫ lieDerivative k A D n -
      lieDerivative k A D (n + 1) ≫ (NonUnital.cyclicMap k A (n + 1) ≫
        headDerivative k A E (n + 1) ≫ NonUnital.regularFace k A n 0) =
      NonUnital.cyclicMap k A (n + 1) ≫ headDerivative k A ⁅D, E⁆ (n + 1) ≫
        NonUnital.regularFace k A n 0 := by
    rw [Category.assoc, Category.assoc, ← lieDerivative_firstFace,
      ← Category.assoc, ← Category.assoc, lieDerivative_cyclic]
    rw [Category.assoc, Category.assoc, ← comp_sub, ← sub_comp,
      lieDerivative_head_commutator]
    simp only [Category.assoc]
  dsimp only [contraction]
  calc
    _ = -((NonUnital.cyclicMap k A (n + 1) ≫ headDerivative k A E (n + 1) ≫
          NonUnital.regularFace k A n 0) ≫ lieDerivative k A D n -
        lieDerivative k A D (n + 1) ≫ (NonUnital.cyclicMap k A (n + 1) ≫
          headDerivative k A E (n + 1) ≫ NonUnital.regularFace k A n 0)) := by
      rw [neg_comp, comp_neg]
      abel
    _ = _ := congrArg Neg.neg h

/-- Linearity of the Lie derivative is inherited from the tensor-factor sum. -/
theorem lieDerivative_add (D E : Derivation k A A) (n : ℕ) :
    lieDerivative k A (D + E) n = lieDerivative k A D n + lieDerivative k A E n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (TensorPower.consEquiv k A n).injective
  simp only [lieDerivative, ModuleCat.hom_add, LinearMap.add_apply, map_add,
    TensorDerivation.level_coordinates]
  change TensorDerivation.sum (D.toLinearMap + E.toLinearMap) (n + 1) _ = _
  rw [TensorDerivation.sum_add]
  rfl

/-- Scalar multiplication of a derivation has the actual scalar action on the Lie derivative. -/
theorem lieDerivative_smul (r : k) (D : Derivation k A A) (n : ℕ) :
    lieDerivative k A (r • D) n = r • lieDerivative k A D n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (TensorPower.consEquiv k A n).injective
  simp only [lieDerivative, ModuleCat.hom_smul, LinearMap.smul_apply, map_smul,
    TensorDerivation.level_coordinates]
  change TensorDerivation.sum (r • D.toLinearMap) (n + 1) _ = _
  rw [TensorDerivation.sum_smul]
  rfl

/-- The earned mixed-complex action is additive in the derivation. -/
theorem lieMixedMap_add (D E : Derivation k A A) :
    lieMixedMap k A (D + E) = lieMixedMap k A D + lieMixedMap k A E := by
  apply MixedComplex.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  exact lieDerivative_add k A D E n

end ModuleCat.Algebra.Hochschild.Cartan
