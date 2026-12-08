/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ConnectionTraceComposition

/-!
# Normalized and homology naturality for coefficient coevaluation and trace

The actual horizontal coevaluation and the finite-free trace
connection equation feed the existing coefficient naturality
theorems. The maps are the native raw and quotient coefficient
maps, and their actual homology maps. No coefficient Connes
operator or derived outcome is supplied. Common carrier height
is required only by these categorical coefficient-map interfaces.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality

variable (k : Type u) [CommRing k] (A : Type (max u v)) [CommRing A] [Algebra k A]
  {M : Type (max u v)} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  [Module.Finite A M] [Module.Projective A M]

/-- The actual normalized coevaluation coefficient map intertwines the original regular and tensor Lie maps. -/
@[reassoc]
theorem coevaluationNormalizedLieChainMap (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    CoefficientLie.normalizedChainMap k A A D (regularConnection k A D) ≫
        Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((coevaluationMap A M).restrictScalars k)
          (fun a x => (coevaluationMap A M).map_smul a x) =
      Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((coevaluationMap A M).restrictScalars k)
          (fun a x => (coevaluationMap A M).map_smul a x) ≫
        CoefficientLie.normalizedChainMap k A (Module.Dual A M ⊗[A] M) D
          (Induced.tensorConnection k A D (Induced.dualConnection k A D c) c) :=
  CoefficientLie.normalizedChainMap_naturality (AlgHom.id k A) ((coevaluationMap A M).restrictScalars k)
    (fun a x => (coevaluationMap A M).map_smul a x) D D (regularConnection k A D)
    (Induced.tensorConnection k A D (Induced.dualConnection k A D c) c) (fun _ => rfl)
    (coevaluationMap_connection k A D c)

/-- The actual raw coevaluation homology map retains the earned coefficient Lie naturality square. -/
@[reassoc]
theorem coevaluationLieHomology (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    CoefficientLie.homologyMap k A A D (regularConnection k A D) n ≫
        HomologicalComplex.homologyMap
          (Symmetric.coefficientChainMap (AlgHom.id k A) ((coevaluationMap A M).restrictScalars k)
            (fun a x => (coevaluationMap A M).map_smul a x)) n =
      HomologicalComplex.homologyMap
          (Symmetric.coefficientChainMap (AlgHom.id k A) ((coevaluationMap A M).restrictScalars k)
            (fun a x => (coevaluationMap A M).map_smul a x)) n ≫
        CoefficientLie.homologyMap k A (Module.Dual A M ⊗[A] M) D
          (Induced.tensorConnection k A D (Induced.dualConnection k A D c) c) n :=
  CoefficientLie.homologyMap_naturality (AlgHom.id k A) ((coevaluationMap A M).restrictScalars k)
    (fun a x => (coevaluationMap A M).map_smul a x) D D (regularConnection k A D)
    (Induced.tensorConnection k A D (Induced.dualConnection k A D c) c) (fun _ => rfl)
    (coevaluationMap_connection k A D c) n

/-- The actual quotient coevaluation homology map has the same earned Lie compatibility. -/
@[reassoc]
theorem coevaluationNormalizedLieHomology (D : Derivation k A A)
    (c : CoefficientConnection k A M D) (n : ℕ) :
    CoefficientLie.normalizedHomologyMap k A A D (regularConnection k A D) n ≫
        HomologicalComplex.homologyMap
          (Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((coevaluationMap A M).restrictScalars k)
            (fun a x => (coevaluationMap A M).map_smul a x)) n =
      HomologicalComplex.homologyMap
          (Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((coevaluationMap A M).restrictScalars k)
            (fun a x => (coevaluationMap A M).map_smul a x)) n ≫
        CoefficientLie.normalizedHomologyMap k A (Module.Dual A M ⊗[A] M) D
          (Induced.tensorConnection k A D (Induced.dualConnection k A D c) c) n :=
  CoefficientLie.normalizedHomologyMap_naturality (AlgHom.id k A) ((coevaluationMap A M).restrictScalars k)
    (fun a x => (coevaluationMap A M).map_smul a x) D D (regularConnection k A D)
    (Induced.tensorConnection k A D (Induced.dualConnection k A D c) c) (fun _ => rfl)
    (coevaluationMap_connection k A D c) n

variable [Module.Free A M]

/-- The actual normalized finite-free trace coefficient map preserves the original coefficient Lie operators. -/
@[reassoc]
theorem traceNormalizedLieChainMap (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    CoefficientLie.normalizedChainMap k A (M →ₗ[A] M) D (Induced.homConnection k A D c c) ≫
        Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((LinearMap.trace A M).restrictScalars k)
          (fun a f => (LinearMap.trace A M).map_smul a f) =
      Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((LinearMap.trace A M).restrictScalars k)
          (fun a f => (LinearMap.trace A M).map_smul a f) ≫
        CoefficientLie.normalizedChainMap k A A D (regularConnection k A D) :=
  CoefficientLie.normalizedChainMap_naturality (AlgHom.id k A) ((LinearMap.trace A M).restrictScalars k)
    (fun a f => (LinearMap.trace A M).map_smul a f) D D (Induced.homConnection k A D c c)
    (regularConnection k A D) (fun _ => rfl) (trace_homConnection k A D c)

/-- Native raw homology retains the actual finite-free trace and coefficient Lie square. -/
@[reassoc]
theorem traceLieHomology (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    CoefficientLie.homologyMap k A (M →ₗ[A] M) D (Induced.homConnection k A D c c) n ≫
        HomologicalComplex.homologyMap
          (Symmetric.coefficientChainMap (AlgHom.id k A) ((LinearMap.trace A M).restrictScalars k)
            (fun a f => (LinearMap.trace A M).map_smul a f)) n =
      HomologicalComplex.homologyMap
          (Symmetric.coefficientChainMap (AlgHom.id k A) ((LinearMap.trace A M).restrictScalars k)
            (fun a f => (LinearMap.trace A M).map_smul a f)) n ≫
        CoefficientLie.homologyMap k A A D (regularConnection k A D) n :=
  CoefficientLie.homologyMap_naturality (AlgHom.id k A) ((LinearMap.trace A M).restrictScalars k)
    (fun a f => (LinearMap.trace A M).map_smul a f) D D (Induced.homConnection k A D c c)
    (regularConnection k A D) (fun _ => rfl) (trace_homConnection k A D c) n

/-- Native quotient homology retains the same actual finite-free trace compatibility. -/
@[reassoc]
theorem traceNormalizedLieHomology (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    CoefficientLie.normalizedHomologyMap k A (M →ₗ[A] M) D (Induced.homConnection k A D c c) n ≫
        HomologicalComplex.homologyMap
          (Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((LinearMap.trace A M).restrictScalars k)
            (fun a f => (LinearMap.trace A M).map_smul a f)) n =
      HomologicalComplex.homologyMap
          (Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((LinearMap.trace A M).restrictScalars k)
            (fun a f => (LinearMap.trace A M).map_smul a f)) n ≫
        CoefficientLie.normalizedHomologyMap k A A D (regularConnection k A D) n :=
  CoefficientLie.normalizedHomologyMap_naturality (AlgHom.id k A) ((LinearMap.trace A M).restrictScalars k)
    (fun a f => (LinearMap.trace A M).map_smul a f) D D (Induced.homConnection k A D c c)
    (regularConnection k A D) (fun _ => rfl) (trace_homConnection k A D c) n

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality
