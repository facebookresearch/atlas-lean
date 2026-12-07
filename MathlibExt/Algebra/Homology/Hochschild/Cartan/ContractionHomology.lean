/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientNaturality
public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ContractionBoundary
public import MathlibExt.Algebra.Homology.ChainComplex.SignedLoweringNaturality

/-!
# The actual degree-lowering contraction on Hochschild homology

The proved contraction/b relation supplies the native degree-one
cocycle after the embedding n↦−n. Native shift and extension
comparisons then give HH_(n+1)(A,M)→HH_n(A,M), and the same map
on normalized homology. These are maps of the existing homology
objects, with naturality earned by the actual coefficient maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex

universe u v v' w z

namespace ModuleCat.Algebra.Hochschild.Cartan.Coefficients

section IndependentHeights

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

local notation "K" => Symmetric.chainComplex k A M
local notation "N" => Symmetric.normalizedChainComplex k A M
local notation "e" => ComplexShape.embeddingDownNat

/-- The actual coefficient contraction is a closed degree-one cochain in the native regrading. -/
def contractionCocycle (D : Derivation k A A) : Cocycle (K.extend e) (K.extend e) 1 :=
  ChainComplex.SignedLowering.cocycle K K (contraction k A M D) (contraction_b k A M D)

/-- The native signed shift-map constructor consumes the earned contraction/b theorem. -/
def contractionShiftMap (D : Derivation k A A) : K.extend e ⟶ (K.extend e)⟦(1 : ℤ)⟧ :=
  ChainComplex.SignedLowering.shiftedMap K K (contraction k A M D) (contraction_b k A M D)

/-- The native cochain component is precisely contraction on the actual tensor degree. -/
theorem contractionCocycle_v (D : Derivation k A A) (n : ℕ) :
    (contractionCocycle k A M D : Cochain (K.extend e) (K.extend e) 1).v
        (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega) =
      (K.extendXIso e rfl).hom ≫ contraction k A M D n ≫ (K.extendXIso e rfl).inv :=
  ChainComplex.SignedLowering.cochain_v K K (contraction k A M D) n rfl rfl _

/-- The actual contraction map on the original symmetric Hochschild homology objects. -/
def homologyContraction (D : Derivation k A A) (n : ℕ) : K.homology (n + 1) ⟶ K.homology n :=
  ChainComplex.SignedLowering.homologyMap K K (contraction k A M D) (contraction_b k A M D) n

/-- The actual normalized contraction is also a native degree-one cocycle. -/
def normalizedContractionCocycle (D : Derivation k A A) : Cocycle (N.extend e) (N.extend e) 1 :=
  ChainComplex.SignedLowering.cocycle N N (normalizedContraction k A M D)
    (normalizedContraction_b k A M D)

/-- The actual signed shift map for the existing normalized coefficient complex. -/
def normalizedContractionShiftMap (D : Derivation k A A) : N.extend e ⟶ (N.extend e)⟦(1 : ℤ)⟧ :=
  ChainComplex.SignedLowering.shiftedMap N N (normalizedContraction k A M D)
    (normalizedContraction_b k A M D)

/-- The normalized degree-lowering map on the actual normalized homology objects. -/
def normalizedHomologyContraction (D : Derivation k A A) (n : ℕ) :
    N.homology (n + 1) ⟶ N.homology n :=
  ChainComplex.SignedLowering.homologyMap N N (normalizedContraction k A M D)
    (normalizedContraction_b k A M D) n

/-- The native normalization map preserves the actual degree-lowering homology operation. -/
@[reassoc]
theorem normalization_homologyContraction (D : Derivation k A A) (n : ℕ) :
    homologyContraction k A M D n ≫
        HomologicalComplex.homologyMap (Symmetric.normalizationProjection k A M) n =
      HomologicalComplex.homologyMap (Symmetric.normalizationProjection k A M) (n + 1) ≫
        normalizedHomologyContraction k A M D n :=
  ChainComplex.SignedLowering.homologyMap_naturality
    (contraction k A M D) (normalizedContraction k A M D)
    (contraction_b k A M D) (normalizedContraction_b k A M D)
    (Symmetric.normalizationProjection k A M) (Symmetric.normalizationProjection k A M)
    (fun m => (normalization_contraction k A M D m).symm) n

end IndependentHeights

section CommonCoefficientHeight

variable {k : Type u} [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {B : Type v'} [CommRing B] [Algebra k B]
  {M N : Type (max u v v' z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module B N]
  [SMulCommClass k A M] [SMulCommClass k B N]
  [IsScalarTower k A M] [IsScalarTower k B N]

/-- Compatible algebra/coefficient change preserves contraction on the actual raw homology objects. -/
@[reassoc]
theorem homologyContraction_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, g (DA a) = DB (g a)) (n : ℕ) :
    homologyContraction k A M DA n ≫
        HomologicalComplex.homologyMap (Symmetric.coefficientChainMap.{u, v, v', z} g f hf) n =
      HomologicalComplex.homologyMap (Symmetric.coefficientChainMap.{u, v, v', z} g f hf) (n + 1) ≫
        homologyContraction k B N DB n :=
  ChainComplex.SignedLowering.homologyMap_naturality
    (contraction k A M DA) (contraction k B N DB)
    (contraction_b k A M DA) (contraction_b k B N DB)
    (Symmetric.coefficientChainMap.{u, v, v', z} g f hf)
    (Symmetric.coefficientChainMap.{u, v, v', z} g f hf)
    (fun m => (coefficientChainMap_contraction g f hf DA DB hD m).symm) n

/-- The native normalized coefficient map preserves normalized homology contraction. -/
@[reassoc]
theorem normalizedHomologyContraction_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, g (DA a) = DB (g a)) (n : ℕ) :
    normalizedHomologyContraction k A M DA n ≫
        HomologicalComplex.homologyMap (Symmetric.normalizedCoefficientMap.{u, v, v', z} g f hf) n =
      HomologicalComplex.homologyMap (Symmetric.normalizedCoefficientMap.{u, v, v', z} g f hf) (n + 1) ≫
        normalizedHomologyContraction k B N DB n :=
  ChainComplex.SignedLowering.homologyMap_naturality
    (normalizedContraction k A M DA) (normalizedContraction k B N DB)
    (normalizedContraction_b k A M DA) (normalizedContraction_b k B N DB)
    (Symmetric.normalizedCoefficientMap.{u, v, v', z} g f hf)
    (Symmetric.normalizedCoefficientMap.{u, v, v', z} g f hf)
    (fun m => (normalizedCoefficientMap_contraction g f hf DA DB hD m).symm) n

end CommonCoefficientHeight

end ModuleCat.Algebra.Hochschild.Cartan.Coefficients
