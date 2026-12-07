/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientLieContraction
public import MathlibExt.Algebra.Homology.ChainComplex.SignedLoweringCommutator

/-!
# The coefficient Cartan commutator on actual Hochschild homology

The coefficient Lie operation is an earned chain map and contraction
is an earned signed degree-lowering map. Their proved component
commutator transfers through the native shift and homology interfaces.
The resulting equation is on the existing raw and normalized homology
objects, with the native derivation bracket and original signs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- The actual coefficient Cartan relation holds on the original Hochschild homology objects. -/
theorem homology_contraction_commutator (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (n : ℕ) :
    Coefficients.homologyContraction k A M E n ≫ homologyMap k A M D c n -
      homologyMap k A M D c (n + 1) ≫ Coefficients.homologyContraction k A M E n =
        Coefficients.homologyContraction k A M ⁅D, E⁆ n :=
  ChainComplex.SignedLowering.homologyMap_commutator
    (Coefficients.contraction k A M E) (Coefficients.contraction k A M ⁅D, E⁆)
    (Coefficients.contraction_b k A M E) (Coefficients.contraction_b k A M ⁅D, E⁆)
    (chainMap k A M D c) (fun m => by
      simpa only [chainMap_f] using contraction_commutator k A M D E c m) n

/-- The same earned relation holds on the actual normalized Hochschild homology objects. -/
theorem normalized_homology_contraction_commutator (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (n : ℕ) :
    Coefficients.normalizedHomologyContraction k A M E n ≫ normalizedHomologyMap k A M D c n -
      normalizedHomologyMap k A M D c (n + 1) ≫ Coefficients.normalizedHomologyContraction k A M E n =
        Coefficients.normalizedHomologyContraction k A M ⁅D, E⁆ n :=
  ChainComplex.SignedLowering.homologyMap_commutator
    (Coefficients.normalizedContraction k A M E) (Coefficients.normalizedContraction k A M ⁅D, E⁆)
    (Coefficients.normalizedContraction_b k A M E) (Coefficients.normalizedContraction_b k A M ⁅D, E⁆)
    (normalizedChainMap k A M D c) (fun m => by
      simpa only [normalizedChainMap_f] using normalized_contraction_commutator k A M D E c m) n

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie
