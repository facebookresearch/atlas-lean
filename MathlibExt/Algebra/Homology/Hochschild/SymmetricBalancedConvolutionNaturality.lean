/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricBalancedConvolutionBoundary
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricAlgebraChangeMaps
public import MathlibExt.LinearAlgebra.TensorPower.ShuffleCutNaturality
public import MathlibExt.Algebra.Homology.ChainGradedPairingPositiveImages

/-!
# Naturality and factorization of proper balanced convolution

The signed shuffle at each degree cut is natural under a uniform linear map on its
tensor factors. Consequently the both-positive convolution is natural in both the
coefficient module and the algebra. The existing balanced boundary identity makes
it a chain operator. Its image lies in the proper-shuffle relation subcomplex, so
it factors through that subcomplex and is annihilated by the proper quotient.

Factorwise normalization commutes with this operator and gives its normalized
chain operator. All statements are integral and require neither rational scalars
nor flatness of the coefficient module.

For proper shuffle relations and convolution, see J.-L. Loday, *Cyclic Homology*,
second edition, §§4.2 and 4.5.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct BigOperators MonoidalCategory

universe u v v' w w' z


namespace ModuleCat.Algebra.Hochschild.Symmetric

attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- The proper balanced convolution is a chain endomorphism of the A-linear raw
Hochschild complex. The degree-one endpoint is supplied by the symmetric boundary law. -/
def algebraProperShuffleConvolutionChainMap : algebraRawComplex k A M ⟶ algebraRawComplex k A M :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom (algebraProperShuffleConvolutionTwo k A M n)) (by
    intro n
    apply ModuleCat.hom_ext
    dsimp only [algebraRawComplex]
    simp only [ChainComplex.of_d, algebraRawDifferential,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    change (algebraBoundary k A M n).comp (algebraProperShuffleConvolutionTwo k A M (n + 1)) =
      (algebraProperShuffleConvolutionTwo k A M n).comp (algebraBoundary k A M n)
    cases n with
    | zero => simp only [algebraBoundary_zero, LinearMap.zero_comp, LinearMap.comp_zero]
    | succ n => exact algebraProperShuffleConvolutionTwo_boundary k A M n)

/-- The proper convolution chain operator has the original balanced convolution in each degree. -/
@[simp]
theorem algebraProperShuffleConvolutionChainMap_f (n : ℕ) :
    (algebraProperShuffleConvolutionChainMap k A M).f n =
      ModuleCat.ofHom (algebraProperShuffleConvolutionTwo k A M n) := rfl

/-- Every value of a balanced shuffle of two positive degrees lies in the proper relation
module. Surjectivity of the ground-to-algebra tensor comparison reduces this to the native
pairing-image inclusion. -/
theorem algebraShufflePairCutAt_mem_positiveRelations (p q n : ℕ) (h : p + q = n)
    (hp : 0 < p) (hq : 0 < q)
    (x : (ULift.{w} A ⊗[k] TensorPower k p A) ⊗[A]
      (M ⊗[k] TensorPower k q A)) :
    algebraShufflePairCutAt k A M p q n h x ∈ algebraPositiveRelations k A M n := by
  letI : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)
  obtain ⟨y, rfl⟩ := algebraTensorComparison_surjective k A M p q x
  have hm := HomologicalComplex.ChainGradedPairing.pairAt_mem_positiveImages
    (pairing.{u, v, w} k A M) p q n h hp hq y
  have hc := DFunLike.congr_fun (algebraShufflePairCutAt_comparison k A M p q n h) y
  change algebraShufflePairCutAt k A M p q n h (algebraTensorComparison k A M p q y) ∈
    HomologicalComplex.ChainGradedPairing.positiveImages (pairing.{u, v, w} k A M) n
  rw [← hc] at hm
  exact hm

/-- A both-positive cut endomorphism takes every raw tensor chain into the proper
relation module in the same degree. -/
theorem algebraShuffleCutEnd_mem_positiveRelations {n : ℕ}
    (c : TensorPower.ProperShuffleDegreeCut n) (x : M ⊗[k] TensorPower k n A) :
    algebraShuffleCutEnd k A M c.val x ∈ algebraPositiveRelations k A M n := by
  exact algebraShufflePairCutAt_mem_positiveRelations k A M
    c.val.val.1 c.val.val.2 n c.val.property c.property.1 c.property.2
      (algebraDeconcatCutAt k A M c.val.val.1 c.val.val.2 n c.val.property x)

/-- Proper balanced convolution has image contained in the proper-shuffle relations. -/
theorem algebraProperShuffleConvolutionTwo_mem_positiveRelations (n : ℕ)
    (x : M ⊗[k] TensorPower k n A) :
    algebraProperShuffleConvolutionTwo k A M n x ∈ algebraPositiveRelations k A M n := by
  classical
  rw [algebraProperShuffleConvolutionTwo, LinearMap.sum_apply]
  apply (algebraPositiveRelations k A M n).sum_mem
  intro c _
  exact algebraShuffleCutEnd_mem_positiveRelations k A M c x

/-- The proper quotient annihilates the convolution already at the level of A-linear modules. -/
theorem algebraProperShuffleConvolutionTwo_mkQ (n : ℕ) :
    ((algebraPositiveRelations k A M n).mkQ).comp
        (algebraProperShuffleConvolutionTwo k A M n) = 0 := by
  apply LinearMap.ext
  intro x
  change algebraProperShuffleConvolutionTwo k A M n x ∈
    LinearMap.ker (algebraPositiveRelations k A M n).mkQ
  simpa only [Submodule.ker_mkQ] using
    algebraProperShuffleConvolutionTwo_mem_positiveRelations k A M n x

/-- The convolution regarded as a map into the actual proper relation module. -/
def algebraProperConvolutionToRelationsLevel (n : ℕ) :
    M ⊗[k] TensorPower k n A →ₗ[A] algebraPositiveRelations k A M n :=
  (algebraProperShuffleConvolutionTwo k A M n).codRestrict
    (algebraPositiveRelations k A M n)
    (algebraProperShuffleConvolutionTwo_mem_positiveRelations k A M n)

/-- Proper convolution factors as a chain map into the proper relation subcomplex. The
chain equation is inherited from the balanced convolution boundary identity. -/
def algebraProperConvolutionToRelations :
    algebraRawComplex k A M ⟶ algebraPositiveRelationComplex k A M :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom (algebraProperConvolutionToRelationsLevel k A M n)) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom
      ((algebraProperShuffleConvolutionChainMap k A M).comm (n + 1) n) x
    change algebraBoundary k A M n (algebraProperShuffleConvolutionTwo k A M (n + 1) x) =
      algebraProperShuffleConvolutionTwo k A M n (algebraBoundary k A M n x) at h
    dsimp only [algebraRawComplex, algebraPositiveRelationComplex]
    simp only [ChainComplex.of_d, algebraRawDifferential, algebraPositiveRelationDifferential,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    exact h)

/-- Inclusion of the relation factor recovers the original proper convolution chain operator. -/
@[reassoc]
theorem algebraProperConvolutionToRelations_inclusion :
    algebraProperConvolutionToRelations k A M ≫ algebraPositiveRelationInclusion k A M =
      algebraProperShuffleConvolutionChainMap k A M := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The proper quotient projection annihilates the convolution as a chain map. -/
@[reassoc]
theorem algebraProperShuffleConvolutionChainMap_projection :
    algebraProperShuffleConvolutionChainMap k A M ≫ algebraRawPositiveProjection k A M = 0 := by
  rw [← algebraProperConvolutionToRelations_inclusion, Category.assoc,
    algebraPositiveRelationInclusion_projection, comp_zero]

/-- The proper quotient homology map annihilates the induced convolution operator
in every degree. -/
theorem algebraProperShuffleConvolution_homology_projection (n : ℕ) :
    HomologicalComplex.homologyMap (algebraProperShuffleConvolutionChainMap k A M) n ≫
        HomologicalComplex.homologyMap (algebraRawPositiveProjection k A M) n = 0 := by
  rw [← HomologicalComplex.homologyMap_comp,
    algebraProperShuffleConvolutionChainMap_projection, HomologicalComplex.homologyMap_zero]

/-- The normalized proper convolution acts on the quotient tensor tails, with the A-action
remaining on M. It uses the same integral both-positive cut operator. -/
def algebraNormalizedProperShuffleConvolutionTwo (n : ℕ) :
    Module.End A (M ⊗[k] TensorPower k n (ModuleCat.Algebra.Hochschild.quotientCarrier k A)) :=
  TensorProduct.AlgebraTensorModule.lTensor A M
    (TensorPower.properShuffleConvolutionTwo
      (V := ModuleCat.Algebra.Hochschild.quotientCarrier k A) n)

/-- Restriction of the normalized A-linear convolution is the coefficient tensor map of
the integral proper convolution on quotient tails. -/
theorem algebraNormalizedProperShuffleConvolutionTwo_restrictScalars (n : ℕ) :
    (algebraNormalizedProperShuffleConvolutionTwo k A M n).restrictScalars k =
      TensorProduct.map LinearMap.id
        (TensorPower.properShuffleConvolutionTwo
          (V := ModuleCat.Algebra.Hochschild.quotientCarrier k A) n) := rfl

/-- Proper convolution commutes with factorwise normalization on every raw chain. -/
theorem algebraProperShuffleConvolutionTwo_normalization (n : ℕ)
    (x : M ⊗[k] TensorPower k n A) :
    algebraNormalizedProperShuffleConvolutionTwo k A M n
        (algebraNormalizationLevelMap k A M n x) =
      algebraNormalizationLevelMap k A M n (algebraProperShuffleConvolutionTwo k A M n x) := by
  have h := TensorPower.coefficientProperShuffleConvolutionTwo_naturality n
    (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (LinearMap.id : M →ₗ[k] M)
  rw [← totalProperCoefficientShuffleCutEnd_eq_map,
    ← algebraProperShuffleConvolutionTwo_restrictScalars,
    ← algebraNormalizedProperShuffleConvolutionTwo_restrictScalars] at h
  exact (DFunLike.congr_fun h x).symm

/-- The normalized integral convolution commutes with the descended Hochschild boundary.
Surjectivity of normalization transfers the actual raw chain equation. -/
theorem algebraNormalizedProperShuffleConvolutionTwo_boundary (n : ℕ) :
    (algebraNormalizedBoundary k A M n).comp
        (algebraNormalizedProperShuffleConvolutionTwo k A M (n + 1)) =
      (algebraNormalizedProperShuffleConvolutionTwo k A M n).comp
        (algebraNormalizedBoundary k A M n) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := algebraNormalizationLevelMap_surjective k A M (n + 1) y
  have hc := ConcreteCategory.congr_hom
    ((algebraProperShuffleConvolutionChainMap k A M).comm (n + 1) n) x
  change algebraBoundary k A M n (algebraProperShuffleConvolutionTwo k A M (n + 1) x) =
    algebraProperShuffleConvolutionTwo k A M n (algebraBoundary k A M n x) at hc
  have hb (x : M ⊗[k] TensorPower k (n + 1) A) :
      algebraNormalizedBoundary k A M n (algebraNormalizationLevelMap k A M (n + 1) x) =
        algebraNormalizationLevelMap k A M n (algebraBoundary k A M n x) :=
    nativeNormalizationBoundary_apply k A M n x
  change algebraNormalizedBoundary k A M n
      (algebraNormalizedProperShuffleConvolutionTwo k A M (n + 1)
        (algebraNormalizationLevelMap k A M (n + 1) x)) =
    algebraNormalizedProperShuffleConvolutionTwo k A M n
      (algebraNormalizedBoundary k A M n (algebraNormalizationLevelMap k A M (n + 1) x))
  rw [algebraProperShuffleConvolutionTwo_normalization, hb, hc,
    ← algebraProperShuffleConvolutionTwo_normalization, hb]

/-- The proper convolution on quotient tensor tails is an A-linear normalized chain operator. -/
def algebraNormalizedProperShuffleConvolutionChainMap :
    algebraNormalizedChainComplex k A M ⟶ algebraNormalizedChainComplex k A M :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom (algebraNormalizedProperShuffleConvolutionTwo k A M n)) (by
    intro n
    apply ModuleCat.hom_ext
    dsimp only [algebraNormalizedChainComplex]
    simp only [ChainComplex.of_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    exact algebraNormalizedProperShuffleConvolutionTwo_boundary k A M n)

/-- Normalization intertwines the raw and normalized proper convolution chain operators. -/
@[reassoc]
theorem algebraNormalizationProjection_properConvolution :
    algebraNormalizationProjection k A M ≫ algebraNormalizedProperShuffleConvolutionChainMap k A M =
      algebraProperShuffleConvolutionChainMap k A M ≫ algebraNormalizationProjection k A M := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact algebraProperShuffleConvolutionTwo_normalization k A M n x

section Naturality

variable {B : Type v'} [CommRing B] [Algebra k B]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N]
  [SMulCommClass k B N] [IsScalarTower k B N]

/-- The underlying proper convolution is natural under an algebra map and an arbitrary
ground-linear coefficient map. Action compatibility is only needed to make that tensor
map a Hochschild chain map. -/
theorem algebraProperShuffleConvolutionTwo_naturality (g : A →ₐ[k] B)
    (f : M →ₗ[k] N) (n : ℕ) :
    (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n).comp
        ((algebraProperShuffleConvolutionTwo k A M n).restrictScalars k) =
      ((algebraProperShuffleConvolutionTwo k B N n).restrictScalars k).comp
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n) := by
  rw [algebraProperShuffleConvolutionTwo_restrictScalars,
    algebraProperShuffleConvolutionTwo_restrictScalars,
    totalProperCoefficientShuffleCutEnd_eq_map, totalProperCoefficientShuffleCutEnd_eq_map]
  exact TensorPower.coefficientProperShuffleConvolutionTwo_naturality n g.toLinearMap f

/-- Proper convolution commutes with the algebra-linear change map to restriction of
scalars of the target complex, at the common height of all independent carriers. -/
@[reassoc]
theorem algebraProperShuffleConvolutionChainMap_changeMapAt (g : A →ₐ[k] B)
    (f : M →ₛₗ[g.toRingHom] N) :
    algebraRawChangeMapAt.{u, v, v', w, w', z} g f ≫
        ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (algebraProperShuffleConvolutionChainMap k B (ULift.{max u v v' w w' z} N)) =
      algebraProperShuffleConvolutionChainMap k A (ULift.{max u v v' w w' z} M) ≫
        algebraRawChangeMapAt.{u, v, v', w, w', z} g f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (DFunLike.congr_fun
    (algebraProperShuffleConvolutionTwo_naturality k A
      (ULift.{max u v v' w w' z} M) g
        (semilinearCoefficientGroundMap g
          (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f)) n) x).symm

end Naturality

end ModuleCat.Algebra.Hochschild.Symmetric
