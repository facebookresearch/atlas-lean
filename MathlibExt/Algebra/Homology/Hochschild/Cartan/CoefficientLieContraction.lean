/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientLieChain
public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ConnectionBracket

/-!
# All-degree coefficient Lie/contraction commutators

The connection's module Leibniz rule handles the derivative of the
contracted coefficient. The finite tail sums cancel except at the
contracted last factor, where D(Ea)−E(Da) is the native derivation
bracket. This earns the full coefficient Cartan commutator in every
incoming positive chain degree. Native normalization transfers it
to the actual quotient contraction and normalized Lie operator.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- The genuine module connection law earns the all-degree coefficient Lie/contraction commutator. -/
theorem contraction_commutator (D E : Derivation k A A) (c : CoefficientConnection k A M D)
    (n : ℕ) :
    Coefficients.contraction k A M E n ≫ coefficientLie k A M D c n -
      coefficientLie k A M D c (n + 1) ≫ Coefficients.contraction k A M E n =
        Coefficients.contraction k A M ⁅D, E⁆ n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  have hlast (i : Fin n) : Function.update a i.castSucc (D (a i.castSucc)) (Fin.last n) =
      a (Fin.last n) := by simp
  simp only [ModuleCat.hom_sub, ModuleCat.hom_comp, LinearMap.sub_apply, LinearMap.comp_apply,
    coefficientLie_tprod, Coefficients.contraction_tprod, map_smul, map_add, map_sum,
    Fin.sum_univ_castSucc, dropLast_update_castSucc, dropLast_update_last, Function.update_same,
    hlast]
  rw [c.leibniz]
  simp only [Derivation.commutator_apply, sub_smul, TensorProduct.add_tmul, TensorProduct.sub_tmul,
    smul_add, smul_sub, Finset.smul_sum, hochschildDropLast]
  abel

/-- Evaluating the earned commutator keeps the actual coefficient action, tail order and sign. -/
theorem contraction_commutator_apply (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (n : ℕ)
    (x : (Symmetric.chainComplex k A M).X (n + 1)) :
    (coefficientLie k A M D c n).hom ((Coefficients.contraction k A M E n).hom x) -
      (Coefficients.contraction k A M E n).hom ((coefficientLie k A M D c (n + 1)).hom x) =
        (Coefficients.contraction k A M ⁅D, E⁆ n).hom x :=
  ConcreteCategory.congr_hom (contraction_commutator k A M D E c n) x

/-- The actual normalized coefficient operators satisfy the same all-degree Cartan commutator. -/
theorem normalized_contraction_commutator (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (n : ℕ) :
    Coefficients.normalizedContraction k A M E n ≫ coefficientNormalizedLie k A M D c n -
      coefficientNormalizedLie k A M D c (n + 1) ≫ Coefficients.normalizedContraction k A M E n =
        Coefficients.normalizedContraction k A M ⁅D, E⁆ n := by
  apply (cancel_epi (Coefficients.normalization k A M (n + 1))).1
  simp only [comp_sub, Category.assoc]
  rw [Coefficients.normalization_contraction_assoc, normalization,
    normalization_assoc, Coefficients.normalization_contraction,
    Coefficients.normalization_contraction]
  have h := congrArg (fun f => f ≫ Coefficients.normalization k A M n)
    (contraction_commutator k A M D E c n)
  simpa only [sub_comp, Category.assoc] using h

/-- The actual normalized commutator has its componentwise equation on every quotient chain. -/
theorem normalized_contraction_commutator_apply (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (n : ℕ)
    (x : (Symmetric.normalizedChainComplex k A M).X (n + 1)) :
    (coefficientNormalizedLie k A M D c n).hom
        ((Coefficients.normalizedContraction k A M E n).hom x) -
      (Coefficients.normalizedContraction k A M E n).hom
        ((coefficientNormalizedLie k A M D c (n + 1)).hom x) =
          (Coefficients.normalizedContraction k A M ⁅D, E⁆ n).hom x :=
  ConcreteCategory.congr_hom (normalized_contraction_commutator k A M D E c n) x

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie
