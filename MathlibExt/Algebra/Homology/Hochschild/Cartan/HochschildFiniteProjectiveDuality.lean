/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ConnectionTrace

/-!
# Actual Hochschild coefficient maps from finite-projective connection duality

The native tensor–Hom and reflexivity equivalences are earned
from finite projectivity. Their already proved connection equations
give actual raw/normalized coefficient gauge isomorphisms and
homology conjugation. Horizontal coevaluation and native finite-free
trace give their actual coefficient Lie naturality squares.
The categorical interfaces retain their explicit common carrier height.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v z

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality

section CommonCoefficientHeight

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M N : Type (max u v z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module A N]
  [SMulCommClass k A M] [SMulCommClass k A N]
  [IsScalarTower k A M] [IsScalarTower k A N]
  [Module.Finite A M] [Module.Projective A M]

/-- Native finite-projective tensor–Hom duality gives the actual coefficient Hochschild chain isomorphism. -/
def tensorHomChainIso :
    Symmetric.chainComplex k A (Module.Dual A M ⊗[A] N) ≅ Symmetric.chainComplex k A (M →ₗ[A] N) :=
  Gauge.chainIso k A (dualTensorHomEquiv A M N)

/-- Its actual normalized coefficient isomorphism uses the same earned native equivalence. -/
def tensorHomNormalizedChainIso :
    Symmetric.normalizedChainComplex k A (Module.Dual A M ⊗[A] N) ≅
      Symmetric.normalizedChainComplex k A (M →ₗ[A] N) :=
  Gauge.normalizedChainIso k A (dualTensorHomEquiv A M N)

/-- The actual tensor–Hom coefficient connection conjugates the native raw Lie chain maps. -/
theorem tensorHomLieChainMap (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D) :
    CoefficientLie.chainMap k A (M →ₗ[A] N) D (Induced.homConnection k A D cM cN) =
      (tensorHomChainIso k A).inv ≫ CoefficientLie.chainMap k A (Module.Dual A M ⊗[A] N) D
        (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) cN) ≫
          (tensorHomChainIso k A).hom := by
  have h := Gauge.chainMap_conjugation k A (dualTensorHomEquiv A M N) D
    (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) cN)
  rw [dualTensorHomEquiv_transport] at h
  exact h

/-- The actual normalized tensor–Hom Lie maps retain the same native connection conjugation. -/
theorem tensorHomNormalizedLieChainMap (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D) :
    CoefficientLie.normalizedChainMap k A (M →ₗ[A] N) D (Induced.homConnection k A D cM cN) =
      (tensorHomNormalizedChainIso k A).inv ≫ CoefficientLie.normalizedChainMap k A (Module.Dual A M ⊗[A] N) D
        (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) cN) ≫
          (tensorHomNormalizedChainIso k A).hom := by
  have h := Gauge.normalizedChainMap_conjugation k A (dualTensorHomEquiv A M N) D
    (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) cN)
  rw [dualTensorHomEquiv_transport] at h
  exact h

/-- The earned tensor–Hom equivalence gives the actual native coefficient homology isomorphism. -/
def tensorHomHomologyIso (i : ℕ) :
    (Symmetric.chainComplex k A (Module.Dual A M ⊗[A] N)).homology i ≅
      (Symmetric.chainComplex k A (M →ₗ[A] N)).homology i :=
  Gauge.homologyIso k A (dualTensorHomEquiv A M N) i

/-- Native homology retains the actual finite-projective coefficient Lie conjugation. -/
theorem tensorHomLieHomology (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D) (i : ℕ) :
    CoefficientLie.homologyMap k A (M →ₗ[A] N) D (Induced.homConnection k A D cM cN) i =
      (tensorHomHomologyIso k A i).inv ≫ CoefficientLie.homologyMap k A (Module.Dual A M ⊗[A] N) D
        (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) cN) i ≫
          (tensorHomHomologyIso k A i).hom := by
  have h := Gauge.homology_conjugation k A (dualTensorHomEquiv A M N) D
    (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) cN) i
  rw [dualTensorHomEquiv_transport] at h
  exact h

/-- Earned finite-projective reflexivity gives the actual raw coefficient chain isomorphism. -/
def reflexivityChainIso : Symmetric.chainComplex k A M ≅
    Symmetric.chainComplex k A (Module.Dual A (Module.Dual A M)) :=
  Gauge.chainIso k A (Module.evalEquiv A M)

/-- The actual double-dual connection conjugates coefficient Lie maps through the earned reflexivity map. -/
theorem reflexivityLieChainMap (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    CoefficientLie.chainMap k A (Module.Dual A (Module.Dual A M)) D
        (Induced.dualConnection k A D (Induced.dualConnection k A D c)) =
      (reflexivityChainIso k A).inv ≫ CoefficientLie.chainMap k A M D c ≫
        (reflexivityChainIso k A).hom := by
  have h := Gauge.chainMap_conjugation k A (Module.evalEquiv A M) D c
  rw [evalEquiv_transport] at h
  exact h

end CommonCoefficientHeight

section CommonCarrierHeight

variable (k : Type u) [CommRing k] (A : Type (max u v)) [CommRing A] [Algebra k A]
  {M : Type (max u v)} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M] [Module.Finite A M] [Module.Projective A M]

/-- Actual horizontal coevaluation gives the native raw coefficient Lie naturality square. -/
@[reassoc]
theorem coevaluationLieChainMap (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    CoefficientLie.chainMap k A A D (regularConnection k A D) ≫
        Symmetric.coefficientChainMap (AlgHom.id k A) ((coevaluationMap A M).restrictScalars k)
          (fun a x => (coevaluationMap A M).map_smul a x) =
      Symmetric.coefficientChainMap (AlgHom.id k A) ((coevaluationMap A M).restrictScalars k)
          (fun a x => (coevaluationMap A M).map_smul a x) ≫
        CoefficientLie.chainMap k A (Module.Dual A M ⊗[A] M) D
          (Induced.tensorConnection k A D (Induced.dualConnection k A D c) c) :=
  CoefficientLie.chainMap_naturality (AlgHom.id k A) ((coevaluationMap A M).restrictScalars k)
    (fun a x => (coevaluationMap A M).map_smul a x) D D (regularConnection k A D)
    (Induced.tensorConnection k A D (Induced.dualConnection k A D c) c) (fun _ => rfl)
    (coevaluationMap_connection k A D c)

variable [Module.Free A M]

/-- The earned native trace equation gives the actual coefficient Hochschild Lie naturality square. -/
@[reassoc]
theorem traceLieChainMap (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    CoefficientLie.chainMap k A (M →ₗ[A] M) D (Induced.homConnection k A D c c) ≫
        Symmetric.coefficientChainMap (AlgHom.id k A) ((LinearMap.trace A M).restrictScalars k)
          (fun a f => (LinearMap.trace A M).map_smul a f) =
      Symmetric.coefficientChainMap (AlgHom.id k A) ((LinearMap.trace A M).restrictScalars k)
          (fun a f => (LinearMap.trace A M).map_smul a f) ≫
        CoefficientLie.chainMap k A A D (regularConnection k A D) :=
  CoefficientLie.chainMap_naturality (AlgHom.id k A) ((LinearMap.trace A M).restrictScalars k)
    (fun a f => (LinearMap.trace A M).map_smul a f) D D (Induced.homConnection k A D c c)
    (regularConnection k A D) (fun _ => rfl) (trace_homConnection k A D c)

end CommonCarrierHeight

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality
