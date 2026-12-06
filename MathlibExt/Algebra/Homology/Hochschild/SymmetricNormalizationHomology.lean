/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.CycleClass
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricDegreeOneDerivations
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricBalancedConvolutionNaturality

/-!
# Normalization on algebra-linear Hochschild homology and cycle classes

The actual algebra-linear normalization homotopy equivalence gives a homology
isomorphism in every degree. It is compatible with semilinear algebra changes
after restriction of target scalars and intertwines proper convolution operators.

Positive-degree cycle classes are formed in native module homology through the
existing short-complex kernel/image quotient. A positive raw cycle is a boundary
if and only if its normalization is a boundary. In degree one, an A-valued
k-derivation can detect a nonzero class for arbitrary compatible coefficients.
No flatness or rational-coefficient hypothesis is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

universe u v v' w w' z

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- Full algebra-linear normalization induces the homology isomorphism earned by the
canonical chain-homotopy equivalence, in every degree. -/
def algebraNormalizationHomologyIso (n : ℕ) :
    (algebraRawComplex k A M).homology n ≅ (algebraNormalizedChainComplex k A M).homology n :=
  (algebraNormalizationHomotopyEquiv k A M).toHomologyIso n

/-- The forward homology comparison is induced by the actual factorwise normalization projection. -/
theorem algebraNormalizationHomologyIso_hom (n : ℕ) :
    (algebraNormalizationHomologyIso k A M n).hom =
      HomologicalComplex.homologyMap (algebraNormalizationProjection k A M) n := rfl

/-- The inverse homology comparison is induced by the actual canonical normalization section. -/
theorem algebraNormalizationHomologyIso_inv (n : ℕ) :
    (algebraNormalizationHomologyIso k A M n).inv =
      HomologicalComplex.homologyMap (algebraNormalizationInverse k A M) n := rfl

/-- The normalization projector acts as the identity on algebra-linear raw homology. -/
theorem algebraRawNativeNormalizationProjector_homology (n : ℕ) :
    HomologicalComplex.homologyMap (algebraRawNativeNormalizationProjector k A M) n =
      𝟙 ((algebraRawComplex k A M).homology n) := by
  simpa only [HomologicalComplex.homologyMap_id] using
    (algebraRawNativeNormalizationHomotopy k A M).homologyMap_eq n

/-- The normalization homology map is injective on the actual module carriers. -/
theorem algebraNormalizationHomologyMap_injective (n : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap
      (algebraNormalizationProjection k A M) n).hom :=
  (algebraNormalizationHomologyIso k A M n).toLinearEquiv.injective

/-- The normalization homology map is surjective on the actual module carriers. -/
theorem algebraNormalizationHomologyMap_surjective (n : ℕ) :
    Function.Surjective (HomologicalComplex.homologyMap
      (algebraNormalizationProjection k A M) n).hom :=
  (algebraNormalizationHomologyIso k A M n).toLinearEquiv.surjective

/-- A positive raw cycle has its class in native algebra-linear Hochschild homology.
The incoming degree is n+2 and the outgoing degree is n. -/
def algebraRawPositiveCycleClass (n : ℕ) (x : M ⊗[k] TensorPower k (n + 1) A)
    (hx : algebraBoundary k A M n x = 0) : (algebraRawComplex k A M).homology (n + 1) :=
  ModuleCat.cycleClassAt (algebraRawComplex k A M) (n + 2) (n + 1) n
    ((ComplexShape.down ℕ).prev_eq'
      (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl))
    ((ComplexShape.down ℕ).next_eq'
      (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)) x (by
      dsimp only [algebraRawComplex]
      rw [ChainComplex.of_d]
      exact hx)

/-- A positive normalized cycle has its class in the native normalized module homology. -/
def algebraNormalizedPositiveCycleClass (n : ℕ)
    (x : M ⊗[k] TensorPower k (n + 1) (ModuleCat.Algebra.Hochschild.quotientCarrier k A))
    (hx : algebraNormalizedBoundary k A M n x = 0) :
    (algebraNormalizedChainComplex k A M).homology (n + 1) :=
  ModuleCat.cycleClassAt (algebraNormalizedChainComplex k A M) (n + 2) (n + 1) n
    ((ComplexShape.down ℕ).prev_eq'
      (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl))
    ((ComplexShape.down ℕ).next_eq'
      (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)) x (by
      dsimp only [algebraNormalizedChainComplex]
      rw [ChainComplex.of_d]
      exact hx)

/-- A positive raw cycle has zero native class exactly when it is an incoming boundary. -/
theorem algebraRawPositiveCycleClass_eq_zero_iff (n : ℕ)
    (x : M ⊗[k] TensorPower k (n + 1) A) (hx : algebraBoundary k A M n x = 0) :
    algebraRawPositiveCycleClass k A M n x hx = 0 ↔
      x ∈ LinearMap.range (algebraBoundary k A M (n + 1)) := by
  unfold algebraRawPositiveCycleClass
  rw [ModuleCat.cycleClassAt_eq_zero_iff]
  dsimp only [algebraRawComplex]
  rw [ChainComplex.of_d]
  rfl

/-- A positive normalized cycle has zero native class exactly when it is a normalized boundary. -/
theorem algebraNormalizedPositiveCycleClass_eq_zero_iff (n : ℕ)
    (x : M ⊗[k] TensorPower k (n + 1) (ModuleCat.Algebra.Hochschild.quotientCarrier k A))
    (hx : algebraNormalizedBoundary k A M n x = 0) :
    algebraNormalizedPositiveCycleClass k A M n x hx = 0 ↔
      x ∈ LinearMap.range (algebraNormalizedBoundary k A M (n + 1)) := by
  unfold algebraNormalizedPositiveCycleClass
  rw [ModuleCat.cycleClassAt_eq_zero_iff]
  dsimp only [algebraNormalizedChainComplex]
  rw [ChainComplex.of_d]
  rfl

/-- The homology normalization map carries the class of a positive raw cycle to the
class of its factorwise normalization. -/
theorem algebraPositiveCycleClass_normalization (n : ℕ)
    (x : M ⊗[k] TensorPower k (n + 1) A) (hx : algebraBoundary k A M n x = 0) :
    (HomologicalComplex.homologyMap (algebraNormalizationProjection k A M) (n + 1)).hom
        (algebraRawPositiveCycleClass k A M n x hx) =
      algebraNormalizedPositiveCycleClass k A M n
        (algebraNormalizationLevelMap k A M (n + 1) x) (by
          have hb : algebraNormalizedBoundary k A M n
              (algebraNormalizationLevelMap k A M (n + 1) x) =
              algebraNormalizationLevelMap k A M n (algebraBoundary k A M n x) :=
            nativeNormalizationBoundary_apply k A M n x
          rw [hb, hx, map_zero]) := by
  have hxK : ((algebraRawComplex k A M).d (n + 1) n).hom x = 0 := by
    dsimp only [algebraRawComplex]
    rw [ChainComplex.of_d]
    exact hx
  have hyK : ((algebraNormalizedChainComplex k A M).d (n + 1) n).hom
      (algebraNormalizationLevelMap k A M (n + 1) x) = 0 := by
    dsimp only [algebraNormalizedChainComplex]
    rw [ChainComplex.of_d]
    change algebraNormalizedBoundary k A M n
      (algebraNormalizationLevelMap k A M (n + 1) x) = 0
    have hb : algebraNormalizedBoundary k A M n
        (algebraNormalizationLevelMap k A M (n + 1) x) =
        algebraNormalizationLevelMap k A M n (algebraBoundary k A M n x) :=
      nativeNormalizationBoundary_apply k A M n x
    rw [hb, hx, map_zero]
  unfold algebraRawPositiveCycleClass algebraNormalizedPositiveCycleClass
  exact ModuleCat.cycleClassAt_naturality (algebraRawComplex k A M)
    (algebraNormalizationProjection k A M) (n + 2) (n + 1) n
    ((ComplexShape.down ℕ).prev_eq'
      (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl))
    ((ComplexShape.down ℕ).next_eq'
      (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)) x hxK hyK

/-- A positive raw cycle is a boundary if and only if its normalization is a boundary.
Injectivity of the earned normalization homology map supplies the reverse implication. -/
theorem algebraPositiveCycle_boundary_iff_normalized (n : ℕ)
    (x : M ⊗[k] TensorPower k (n + 1) A) (hx : algebraBoundary k A M n x = 0) :
    x ∈ LinearMap.range (algebraBoundary k A M (n + 1)) ↔
      algebraNormalizationLevelMap k A M (n + 1) x ∈
        LinearMap.range (algebraNormalizedBoundary k A M (n + 1)) := by
  have hn : algebraNormalizedBoundary k A M n
      (algebraNormalizationLevelMap k A M (n + 1) x) = 0 := by
    have hb : algebraNormalizedBoundary k A M n
        (algebraNormalizationLevelMap k A M (n + 1) x) =
        algebraNormalizationLevelMap k A M n (algebraBoundary k A M n x) :=
      nativeNormalizationBoundary_apply k A M n x
    rw [hb, hx, map_zero]
  rw [← algebraRawPositiveCycleClass_eq_zero_iff k A M n x hx,
    ← algebraNormalizedPositiveCycleClass_eq_zero_iff k A M n _ hn]
  have hc := algebraPositiveCycleClass_normalization k A M n x hx
  constructor
  · intro h
    rw [← hc, h, map_zero]
  · intro h
    apply algebraNormalizationHomologyMap_injective k A M (n + 1)
    exact (hc.trans h).trans (map_zero
      (HomologicalComplex.homologyMap (algebraNormalizationProjection k A M) (n + 1)).hom).symm

/-- Every raw degree-one chain is a cycle with symmetric coefficients, and hence has
its native degree-one Hochschild class. -/
def algebraRawDegreeOneClass (x : M ⊗[k] TensorPower k 1 A) :
    (algebraRawComplex k A M).homology 1 :=
  algebraRawPositiveCycleClass k A M 0 x (by
    simp only [algebraBoundary_zero, LinearMap.zero_apply])

/-- Every normalized degree-one chain has its native normalized Hochschild class. -/
def algebraNormalizedDegreeOneClass
    (x : M ⊗[k] TensorPower k 1 (ModuleCat.Algebra.Hochschild.quotientCarrier k A)) :
    (algebraNormalizedChainComplex k A M).homology 1 :=
  algebraNormalizedPositiveCycleClass k A M 0 x (by
    simp only [algebraNormalizedBoundary_zero, LinearMap.zero_apply])

/-- A nonzero derivation value detects a nonzero native raw degree-one homology class. -/
theorem algebraRawDegreeOneClass_ne_zero_of_derivation (δ : Derivation k A A)
    (x : M ⊗[k] TensorPower k 1 A) (hx : degreeOneDerivation k A M δ x ≠ 0) :
    algebraRawDegreeOneClass k A M x ≠ 0 := by
  intro h
  have hx0 : algebraBoundary k A M 0 x = 0 := by
    simp only [algebraBoundary_zero, LinearMap.zero_apply]
  have hb := (algebraRawPositiveCycleClass_eq_zero_iff k A M 0 x hx0).mp h
  exact degreeOneDerivation_not_boundary k A M δ x hx hb

/-- A nonzero normalized derivation value detects a nonzero actual normalized
Hochschild homology class, including torsion coefficient modules. -/
theorem algebraNormalizedDegreeOneClass_ne_zero_of_derivation (δ : Derivation k A A)
    (x : M ⊗[k] TensorPower k 1 (ModuleCat.Algebra.Hochschild.quotientCarrier k A))
    (hx : normalizedDegreeOneDerivation k A M δ x ≠ 0) :
    algebraNormalizedDegreeOneClass k A M x ≠ 0 := by
  intro h
  have hx0 : algebraNormalizedBoundary k A M 0 x = 0 := by
    simp only [algebraNormalizedBoundary_zero, LinearMap.zero_apply]
  have hb := (algebraNormalizedPositiveCycleClass_eq_zero_iff k A M 0 x hx0).mp h
  exact normalizedDegreeOneDerivation_not_boundary k A M δ x hx hb

/-- The earned normalization homology isomorphism intertwines the raw and normalized
integral proper convolution operators. -/
@[reassoc]
theorem algebraNormalizationHomologyIso_properConvolution (n : ℕ) :
    (algebraNormalizationHomologyIso k A M n).hom ≫
        HomologicalComplex.homologyMap (algebraNormalizedProperShuffleConvolutionChainMap k A M) n =
      HomologicalComplex.homologyMap (algebraProperShuffleConvolutionChainMap k A M) n ≫
        (algebraNormalizationHomologyIso k A M n).hom := by
  rw [algebraNormalizationHomologyIso_hom, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, algebraNormalizationProjection_properConvolution]

section AlgebraChange

variable {B : Type v'} [CommRing B] [Algebra k B]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N]
  [SMulCommClass k B N] [IsScalarTower k B N]

/-- Normalization homology is natural under an actual semilinear algebra change. The
target comparison is obtained by applying restriction of scalars to its earned homotopy
equivalence and then taking native homology. -/
@[reassoc]
theorem algebraNormalizationHomologyIso_changeMapAt (g : A →ₐ[k] B)
    (f : M →ₛₗ[g.toRingHom] N) (n : ℕ) :
    (algebraNormalizationHomologyIso k A (ULift.{max u v v' w w' z} M) n).hom ≫
        HomologicalComplex.homologyMap
          (algebraNormalizedChangeMapAt.{u, v, v', w, w', z} g f) n =
      HomologicalComplex.homologyMap (algebraRawChangeMapAt.{u, v, v', w, w', z} g f) n ≫
        (((ModuleCat.restrictScalars g.toRingHom).mapHomotopyEquiv
          (algebraNormalizationHomotopyEquiv k B
            (ULift.{max u v v' w w' z} N))).toHomologyIso n).hom
          := by
  change HomologicalComplex.homologyMap
      (algebraNormalizationProjection k A (ULift.{max u v v' w w' z} M)) n ≫
        HomologicalComplex.homologyMap
          (algebraNormalizedChangeMapAt.{u, v, v', w, w', z} g f) n =
    HomologicalComplex.homologyMap (algebraRawChangeMapAt.{u, v, v', w, w', z} g f) n ≫
      HomologicalComplex.homologyMap
        (((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex
          (ComplexShape.down ℕ)).map
            (algebraNormalizationProjection k B (ULift.{max u v v' w w' z} N))) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    algebraNormalizationProjection_changeMapAt]

end AlgebraChange

end ModuleCat.Algebra.Hochschild.Symmetric
