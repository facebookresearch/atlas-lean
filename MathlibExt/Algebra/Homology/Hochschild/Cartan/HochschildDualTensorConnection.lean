/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.HochschildDualityNaturality

/-!
# Actual Hochschild dual tensor and double-dual coefficient equivalences

Native finite projectivity earns dual tensor distribution and
reflexivity. The previously proved connection equations give
actual raw and normalized coefficient chain isomorphisms and
their homology isomorphisms. They conjugate the existing Lie
operators with their original coefficients and signs. Common
coefficient height belongs to the native categorical interfaces.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v z

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type (max u v z)} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  [Module.Finite A M] [Module.Projective A M]

/-- Earned native reflexivity gives the actual normalized coefficient chain isomorphism. -/
def reflexivityNormalizedChainIso :
    Symmetric.normalizedChainComplex k A M ≅
      Symmetric.normalizedChainComplex k A (Module.Dual A (Module.Dual A M)) :=
  Gauge.normalizedChainIso k A (Module.evalEquiv A M)

/-- The actual normalized double-dual connection uses the same earned coefficient equivalence. -/
theorem reflexivityNormalizedLieChainMap (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    CoefficientLie.normalizedChainMap k A (Module.Dual A (Module.Dual A M)) D
        (Induced.dualConnection k A D (Induced.dualConnection k A D c)) =
      (reflexivityNormalizedChainIso k A).inv ≫ CoefficientLie.normalizedChainMap k A M D c ≫
        (reflexivityNormalizedChainIso k A).hom := by
  have h := Gauge.normalizedChainMap_conjugation k A (Module.evalEquiv A M) D c
  rw [evalEquiv_transport] at h
  exact h

/-- The native finite-projective evaluation map gives its actual coefficient homology isomorphism. -/
def reflexivityHomologyIso (n : ℕ) :
    (Symmetric.chainComplex k A M).homology n ≅
      (Symmetric.chainComplex k A (Module.Dual A (Module.Dual A M))).homology n :=
  Gauge.homologyIso k A (Module.evalEquiv A M) n

/-- Actual Hochschild homology retains the earned double-dual coefficient connection conjugation. -/
theorem reflexivityLieHomology (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    CoefficientLie.homologyMap k A (Module.Dual A (Module.Dual A M)) D
        (Induced.dualConnection k A D (Induced.dualConnection k A D c)) n =
      (reflexivityHomologyIso k A n).inv ≫ CoefficientLie.homologyMap k A M D c n ≫
        (reflexivityHomologyIso k A n).hom := by
  have h := Gauge.homology_conjugation k A (Module.evalEquiv A M) D c n
  rw [evalEquiv_transport] at h
  exact h

variable {N : Type (max u v z)} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]
  [Module.Finite A N] [Module.Projective A N]

/-- The native dual tensor equivalence gives the actual coefficient Hochschild chain isomorphism. -/
def dualTensorChainIso :
    Symmetric.chainComplex k A (Module.Dual A M ⊗[A] Module.Dual A N) ≅
      Symmetric.chainComplex k A (Module.Dual A (M ⊗[A] N)) :=
  Gauge.chainIso k A (TensorProduct.dualDistribEquiv A M N)

/-- Native quotient coefficients retain the same earned dual tensor equivalence. -/
def dualTensorNormalizedChainIso :
    Symmetric.normalizedChainComplex k A (Module.Dual A M ⊗[A] Module.Dual A N) ≅
      Symmetric.normalizedChainComplex k A (Module.Dual A (M ⊗[A] N)) :=
  Gauge.normalizedChainIso k A (TensorProduct.dualDistribEquiv A M N)

/-- The actual dual of the tensor connection conjugates the raw coefficient Lie chain maps. -/
theorem dualTensorLieChainMap (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D) :
    CoefficientLie.chainMap k A (Module.Dual A (M ⊗[A] N)) D
        (Induced.dualConnection k A D (Induced.tensorConnection k A D cM cN)) =
      (dualTensorChainIso k A).inv ≫
        CoefficientLie.chainMap k A (Module.Dual A M ⊗[A] Module.Dual A N) D
          (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) (Induced.dualConnection k A D cN)) ≫
            (dualTensorChainIso k A).hom := by
  have h := Gauge.chainMap_conjugation k A (TensorProduct.dualDistribEquiv A M N) D
    (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) (Induced.dualConnection k A D cN))
  rw [dualDistribEquiv_transport] at h
  exact h

/-- The actual normalized coefficient Lie maps retain the native dual tensor conjugation. -/
theorem dualTensorNormalizedLieChainMap (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D) :
    CoefficientLie.normalizedChainMap k A (Module.Dual A (M ⊗[A] N)) D
        (Induced.dualConnection k A D (Induced.tensorConnection k A D cM cN)) =
      (dualTensorNormalizedChainIso k A).inv ≫
        CoefficientLie.normalizedChainMap k A (Module.Dual A M ⊗[A] Module.Dual A N) D
          (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) (Induced.dualConnection k A D cN)) ≫
            (dualTensorNormalizedChainIso k A).hom := by
  have h := Gauge.normalizedChainMap_conjugation k A (TensorProduct.dualDistribEquiv A M N) D
    (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) (Induced.dualConnection k A D cN))
  rw [dualDistribEquiv_transport] at h
  exact h

/-- The earned native dual tensor map gives the actual coefficient homology isomorphism. -/
def dualTensorHomologyIso (n : ℕ) :
    (Symmetric.chainComplex k A (Module.Dual A M ⊗[A] Module.Dual A N)).homology n ≅
      (Symmetric.chainComplex k A (Module.Dual A (M ⊗[A] N))).homology n :=
  Gauge.homologyIso k A (TensorProduct.dualDistribEquiv A M N) n

/-- Actual Hochschild homology retains the earned dual tensor coefficient Lie conjugation. -/
theorem dualTensorLieHomology (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D) (n : ℕ) :
    CoefficientLie.homologyMap k A (Module.Dual A (M ⊗[A] N)) D
        (Induced.dualConnection k A D (Induced.tensorConnection k A D cM cN)) n =
      (dualTensorHomologyIso k A n).inv ≫
        CoefficientLie.homologyMap k A (Module.Dual A M ⊗[A] Module.Dual A N) D
          (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) (Induced.dualConnection k A D cN)) n ≫
            (dualTensorHomologyIso k A n).hom := by
  have h := Gauge.homology_conjugation k A (TensorProduct.dualDistribEquiv A M N) D
    (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) (Induced.dualConnection k A D cN)) n
  rw [dualDistribEquiv_transport] at h
  exact h

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality
