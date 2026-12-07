/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.Commutators
public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesNaturality

/-!
# Derivation action on the existing Connes total and SBI diagram

The earned regular mixed-complex endomorphism is passed to the existing
Connes totalization and SBI functors. Inclusion and periodicity retain
their native naturality equations. Intertwining algebra derivations give
naturality of these actions. In particular no vanishing of L_D S, or
higher Cartan homotopy, is assumed in constructing the action.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- The Lie action on the existing regular b/B cyclic total. -/
def lieConnesMap (D : Derivation k A A) :
    (CyclicConnes.regularMixed k A).connesTotal ⟶ (CyclicConnes.regularMixed k A).connesTotal :=
  (MixedComplex.connesTotalFunctor (C := ModuleCat.{max u v} k)).map (lieMixedMap k A D)

/-- The actual derivation endomorphism acts on ordinary Hochschild homology. -/
def lieHochschildHomology (D : Derivation k A A) (n : ℕ) :
    (NonUnital.bComplex k A).homology n ⟶ (NonUnital.bComplex k A).homology n :=
  homologyMap (lieChainMap k A D) n

/-- The actual derivation endomorphism acts on the native regular cyclic homology. -/
def lieCyclicHomology (D : Derivation k A A) (n : ℕ) :
    (CyclicConnes.regularMixed k A).connesTotal.homology n ⟶
      (CyclicConnes.regularMixed k A).connesTotal.homology n :=
  (MixedComplex.connesHomologyFunctor (C := ModuleCat.{max u v} k) n).map (lieMixedMap k A D)

/-- Native totalization and homology give the same cyclic action. -/
@[simp]
theorem lieCyclicHomology_eq (D : Derivation k A A) (n : ℕ) :
    lieCyclicHomology k A D n = homologyMap (lieConnesMap k A D) n := rfl

/-- The native SBI diagram functor supplies the actual derivation endomorphism of the entire diagram. -/
def lieSBIDiagramMap (D : Derivation k A A) :
    (MixedComplex.connesSBIDiagramFunctor (C := ModuleCat.{max u v} k)).obj
      (CyclicConnes.regularMixed k A) ⟶
    (MixedComplex.connesSBIDiagramFunctor (C := ModuleCat.{max u v} k)).obj
      (CyclicConnes.regularMixed k A) :=
  (MixedComplex.connesSBIDiagramFunctor (C := ModuleCat.{max u v} k)).map (lieMixedMap k A D)

/-- The derived action retains the original first-column inclusion. -/
@[reassoc]
theorem lieConnesMap_inclusion (D : Derivation k A A) :
    lieChainMap k A D ≫ (CyclicConnes.regularMixed k A).connesOrdinaryInclusion =
      (CyclicConnes.regularMixed k A).connesOrdinaryInclusion ≫ lieConnesMap k A D :=
  MixedComplex.connesOrdinaryInclusion_naturality (lieMixedMap k A D)

/-- The derivation action commutes with the actual period-two map and its native extended target. -/
@[reassoc]
theorem lieConnesMap_periodicity (D : Derivation k A A) :
    lieConnesMap k A D ≫ (CyclicConnes.regularMixed k A).connesPeriodicity =
      (CyclicConnes.regularMixed k A).connesPeriodicity ≫
        HomologicalComplex.extendMap (lieConnesMap k A D) (ComplexShape.embeddingDown'Add (1 : ℕ) 2) :=
  MixedComplex.connesPeriodicity_naturality (lieMixedMap k A D)

variable {A} {B : Type v} [CommRing B] [Algebra k B]

/-- An intertwining algebra map commutes with the earned mixed-complex Lie actions. -/
theorem lieMixedMap_naturality (f : A →ₐ[k] B) (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, f (DA a) = DB (f a)) :
    CyclicConnes.regularAlgebraMap k f ≫ lieMixedMap k B DB =
      lieMixedMap k A DA ≫ CyclicConnes.regularAlgebraMap k f := by
  apply MixedComplex.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact (lieDerivative_naturality k f DA DB hD n).symm

/-- The Connes action is natural under actual intertwining algebra maps. -/
theorem lieConnesMap_naturality (f : A →ₐ[k] B) (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, f (DA a) = DB (f a)) :
    (MixedComplex.connesTotalFunctor (C := ModuleCat.{max u v} k)).map
        (CyclicConnes.regularAlgebraMap k f) ≫ lieConnesMap k B DB =
      lieConnesMap k A DA ≫
        (MixedComplex.connesTotalFunctor (C := ModuleCat.{max u v} k)).map
          (CyclicConnes.regularAlgebraMap k f) := by
  simpa only [lieConnesMap, ← Functor.map_comp] using
    congrArg (MixedComplex.connesTotalFunctor (C := ModuleCat.{max u v} k)).map
      (lieMixedMap_naturality k f DA DB hD)

/-- The complete native SBI diagram action is natural under the same actual algebra map. -/
theorem lieSBIDiagramMap_naturality (f : A →ₐ[k] B) (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, f (DA a) = DB (f a)) :
    (MixedComplex.connesSBIDiagramFunctor (C := ModuleCat.{max u v} k)).map
        (CyclicConnes.regularAlgebraMap k f) ≫ lieSBIDiagramMap k B DB =
      lieSBIDiagramMap k A DA ≫
        (MixedComplex.connesSBIDiagramFunctor (C := ModuleCat.{max u v} k)).map
          (CyclicConnes.regularAlgebraMap k f) := by
  simpa only [lieSBIDiagramMap, ← Functor.map_comp] using
    congrArg (MixedComplex.connesSBIDiagramFunctor (C := ModuleCat.{max u v} k)).map
      (lieMixedMap_naturality k f DA DB hD)

end ModuleCat.Algebra.Hochschild.Cartan
