/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.RegularConnesDerivedCoefficients
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricPairingNaturality
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricShuffleCoordinates
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricEulerianShuffle
public import Mathlib.Algebra.Homology.BifunctorHomotopy

/-!
# Resolved coefficients and the signed normalized shuffle

The existing signed shuffle pairing gives a pairing of normalized complexes by
using the canonical normalization sections and normalizing its output. The
normalization homotopies compare this pairing with the original raw signed
pairing. The public strict section-naturality law preserves actual algebra maps.

Tensor-total with a native coefficient resolution then gives the resolved
shuffle map and its simultaneous algebra/coefficient naturality. There is one
arbitrary ground coefficient module; this construction does not identify the
derived tensor of two nonflat coefficient modules with their ordinary tensor.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.GroundCyclic

variable (k : Type u) [CommRing k]
local notation "C" => ModuleCat.{max u v} k
local notation "c" => ComplexShape.down ℕ

local instance : MonoidalCategoryStruct C :=
  ModuleCat.UniverseTensor.tensorStructure.{u, v} (R := k)
local instance : MonoidalCategory C :=
  ModuleCat.UniverseTensor.monoidalCategory.{u, v} (R := k)
local instance : MonoidalPreadditive C :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{u, v} (R := k)
local instance : MonoidalLinear k C :=
  ModuleCat.UniverseTensor.monoidalLinear.{u, v} (R := k)
local instance (K L : ChainComplex C ℕ) : HomologicalComplex.HasTensor K L :=
  HomologicalComplex₂.hasTotalDownNat _

local notation "U" => Functor.uncurry.obj
  ((curriedTensor C).mapBifunctorHomologicalComplex c c) ⋙
    HomologicalComplex₂.totalFunctor C c c c

variable (A : Type (max u v)) [CommRing A] [Algebra k A]

/-- The two raw regular complexes used by the original signed pairing. -/
abbrev rawShuffleInput : ChainComplex C ℕ :=
  HomologicalComplex.tensorObj (Symmetric.chainComplex k A (ULift.{max u v} A))
    (Symmetric.chainComplex k A A)

/-- The two normalized regular complexes, with the same lifted first coefficient. -/
abbrev normalizedShuffleInput : ChainComplex C ℕ :=
  HomologicalComplex.tensorObj
    (Symmetric.normalizedChainComplex k A (ULift.{max u v} A))
      (Symmetric.normalizedChainComplex k A A)

/-- The original signed raw shuffle with normalization only in its target. -/
def rawNormalizedShuffle : rawShuffleInput k A ⟶ Symmetric.normalizedChainComplex k A A :=
  (Symmetric.pairing.{u, max u v, max u v} k A A).postcomp
    (Symmetric.normalizationProjection k A A)

/-- The normalized shuffle uses the existing canonical sections, original
 signed pairing, and original normalization projection. -/
def normalizedShuffle : normalizedShuffleInput k A ⟶
    Symmetric.normalizedChainComplex k A A :=
  HomologicalComplex.tensorHom
      (Symmetric.normalizationHomotopyEquiv k A (ULift.{max u v} A)).inv
      (Symmetric.normalizationHomotopyEquiv k A A).inv ≫ rawNormalizedShuffle k A

/-- The raw input projection is the native tensor map of both normalization projections. -/
def shuffleInputProjection : rawShuffleInput k A ⟶ normalizedShuffleInput k A :=
  HomologicalComplex.tensorHom
    (Symmetric.normalizationProjection k A (ULift.{max u v} A))
    (Symmetric.normalizationProjection k A A)

/-- Both existing normalization homotopies compare the normalized shuffle
with the original raw signed shuffle, retaining native tensor-total signs. -/
def shuffleNormalizationHomotopy :
    Homotopy (shuffleInputProjection k A ≫ normalizedShuffle k A) (rawNormalizedShuffle k A) := by
  let hR := Symmetric.normalizationHomotopyEquiv k A (ULift.{max u v} A)
  let hM := Symmetric.normalizationHomotopyEquiv k A A
  let h₁ := HomologicalComplex.mapBifunctorMapHomotopy₁ hR.homotopyHomInvId
    (hM.hom ≫ hM.inv) (curriedTensor C) c
  let h₂ := HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 _)
    hM.homotopyHomInvId (curriedTensor C) c
  have he : shuffleInputProjection k A ≫ normalizedShuffle k A =
      U.map (hR.hom ≫ hR.inv, hM.hom ≫ hM.inv) ≫ rawNormalizedShuffle k A := by
    dsimp only [shuffleInputProjection, normalizedShuffle]
    rw [← Category.assoc]
    exact congrArg (fun b => b ≫ rawNormalizedShuffle k A)
      (U.map_comp (hR.hom, hM.hom) (hR.inv, hM.inv)).symm
  refine (Homotopy.ofEq he).trans (((h₁.trans h₂).compRight
    (rawNormalizedShuffle k A)).trans (Homotopy.ofEq ?_))
  rw [U.map_id, Category.id_comp]

/-- The actual signed shuffle and normalized-input pairing induce the same
 homology map after applying the actual input normalization. -/
theorem shuffleNormalization_homology (n : ℕ) :
    HomologicalComplex.homologyMap (shuffleInputProjection k A) n ≫
        HomologicalComplex.homologyMap (normalizedShuffle k A) n =
      HomologicalComplex.homologyMap (rawNormalizedShuffle k A) n := by
  rw [← HomologicalComplex.homologyMap_comp]
  exact (shuffleNormalizationHomotopy k A).homologyMap_eq n

variable {A} {B : Type (max u v)} [CommRing B] [Algebra k B]

/-- Actual regular and coefficient normalized maps act on the two normalized
shuffle inputs. -/
def normalizedShuffleAlgebraMap (g : A →ₐ[k] B) :
    normalizedShuffleInput k A ⟶ normalizedShuffleInput k B :=
  HomologicalComplex.tensorHom
    (Symmetric.normalizedCoefficientMap.{u, max u v, max u v, v} g
      (Symmetric.regularCoefficientMap g.toNonUnitalAlgHom :
        ULift.{max u v} A →ₗ[k] ULift.{max u v} B)
      (Symmetric.regularCoefficientMap_smul g.toNonUnitalAlgHom))
    (regularNormalizedMap k g)

/-- Actual algebra change preserves the normalized signed shuffle. Both
section squares and the raw signed pairing square come from the public provider. -/
@[reassoc]
theorem normalizedShuffle_naturality (g : A →ₐ[k] B) :
    normalizedShuffleAlgebraMap k g ≫ normalizedShuffle k B =
      normalizedShuffle k A ≫ regularNormalizedMap k g := by
  let r := (Symmetric.regularCoefficientMap g.toNonUnitalAlgHom :
    ULift.{max u v} A →ₗ[k] ULift.{max u v} B)
  let hr := Symmetric.regularCoefficientMap_smul g.toNonUnitalAlgHom
  let hM := (fun a m => g.map_mul a m)
  dsimp only [normalizedShuffleAlgebraMap, normalizedShuffle, rawNormalizedShuffle,
    regularNormalizedMap]
  rw [← Category.assoc]
  change U.map (Symmetric.normalizedCoefficientMap g r hr,
      Symmetric.normalizedCoefficientMap g g.toLinearMap hM) ≫
        U.map ((Symmetric.normalizationHomotopyEquiv k B (ULift.{max u v} B)).inv,
          (Symmetric.normalizationHomotopyEquiv k B B).inv) ≫ _ = _
  rw [← U.map_comp, Symmetric.normalizationInverse_coefficientMap,
    Symmetric.normalizationInverse_coefficientMap, U.map_comp, Category.assoc]
  rw [Symmetric.pairing_normalizationProjection_naturality]
  simp only [Category.assoc]

/-- The actual normalized shuffle input with an arbitrary resolved ground coefficient. -/
def resolvedShuffleInput (M : ModuleCat.{max u w} k) :
    ChainComplex (ModuleCat.{max u v w} k) ℕ :=
  ResolvedCoefficientTensor.model k (normalizedShuffleInput k A) M

/-- The resolved shuffle map uses the existing native tensor transformation
of the actual normalized signed chain map. -/
def resolvedNormalizedShuffle (M : ModuleCat.{max u w} k) (n : ℕ) :
    (resolvedShuffleInput k (A := A) M).homology n ⟶
      (normalizedModel k (A := A) M).homology n :=
  (ResolvedCoefficientTensor.complexMap k (normalizedShuffle k A) n).app M

/-- Coefficient and algebra change commute with the actual resolved normalized
shuffle map. No flatness or ordinary tensor output identification is used. -/
@[reassoc]
theorem resolvedNormalizedShuffle_naturality (g : A →ₐ[k] B)
    {M N : ModuleCat.{max u w} k} (f : M ⟶ N) (n : ℕ) :
    ResolvedCoefficientTensor.baseChange k (normalizedShuffleAlgebraMap k g) f n ≫
        resolvedNormalizedShuffle k (A := B) N n =
      resolvedNormalizedShuffle k (A := A) M n ≫ normalizedBaseChange k g f n := by
  have h := congrArg (fun t => HomologicalComplex.homologyMap t n)
    (ResolvedCoefficientTensor.simultaneousChainMap_complexSquare k
      (normalizedShuffle k A) (normalizedShuffle k B)
      (normalizedShuffleAlgebraMap k g) (regularNormalizedMap k g)
      (normalizedShuffle_naturality k g) f)
  simpa only [ResolvedCoefficientTensor.baseChange_eq_homologyMap,
    resolvedNormalizedShuffle, ResolvedCoefficientTensor.complexMap,
    HomologicalComplex.homologyMap_comp] using h

end ModuleCat.Algebra.Hochschild.GroundCyclic
