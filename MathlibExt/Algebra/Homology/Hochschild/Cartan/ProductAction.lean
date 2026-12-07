/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CyclicAction
public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.MixedChainRegrading
public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Functoriality

/-!
# Lie action on the earned Laurent and completed-product models

The nonnegative regular Hochschild mixed complex has an actual constant-weight
regrading. Its mixed-complex Lie endomorphism gives the existing Laurent
coefficient map. The native cutoff is earned from that nonnegative ground,
so the completed-product action is transported through the canonical
comparison, rather than supplied as an outcome. The original coefficient
shift direction and periodicity naturality are retained.
-/

@[expose] public noncomputable section

open CategoryTheory
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic

universe u

namespace ModuleCat.Algebra.Hochschild.Cartan.ProductAction

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- The constant-weight regrading uses the actual nonnegative regular Hochschild mixed ground. -/
abbrev graded : GradedMixed k :=
  MixedChainRegrading.graded (CyclicConnes.regularMixed k A)

/-- Regrading the earned mixed endomorphism gives the actual weightwise Lie map and epsilon compatibility. -/
def regradedLie (D : Derivation k A A) : MixedMap (graded k A) (graded k A) :=
  MixedChainRegrading.map (lieMixedMap k A D)

variable (M : ∀ p : ℤ, NegativeCyclicModel (graded k A) p)

/-- The actual coefficient-wise Lie map on bounded Laurent localization. -/
def lieLaurentMap (D : Derivation k A A) (p : ℤ) :
    LaurentDifferential.complex M p ⟶ LaurentDifferential.complex M p :=
  Functoriality.map (regradedLie k A D) M M p

/-- The localized map has precisely the existing coefficient map at each actual exponent. -/
@[simp]
theorem lieLaurentMap_f (D : Derivation k A A) (p n : ℤ) :
    (lieLaurentMap k A M D p).f n = Functoriality.termMap (regradedLie k A D) p n :=
  Functoriality.map_f (regradedLie k A D) M M p n

/-- The Lie map commutes with the original weighted cochain degree-two periodicity. -/
@[reassoc]
theorem lieLaurentMap_periodicity (D : Derivation k A A) (p : ℤ) :
    lieLaurentMap k A M D p ≫ (Periodicity.iso M p).hom =
      (Periodicity.iso M p).hom ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (2 : ℤ)).map
          (lieLaurentMap k A M D (p - 1)) :=
  Functoriality.periodicity_naturality (regradedLie k A D) M M p

/-- The native diagonal cutoff of the actual regular ground earns the completed comparison. -/
def completion (p : ℤ) :
    LaurentDifferential.complex M p ≅ DiagonalCutoff.productComplex M p :=
  MixedChainRegrading.completedComparison (CyclicConnes.regularMixed k A) M p

/-- The completed-product Lie action is constructed through the earned canonical comparison. -/
def lieCompletedMap (D : Derivation k A A) (p : ℤ) :
    DiagonalCutoff.productComplex M p ⟶ DiagonalCutoff.productComplex M p :=
  (completion k A M p).inv ≫ lieLaurentMap k A M D p ≫ (completion k A M p).hom

/-- The constructed completed action retains the actual Laurent inclusion. -/
@[reassoc]
theorem lieCompletedMap_inclusion (D : Derivation k A A) (p : ℤ) :
    lieLaurentMap k A M D p ≫ DiagonalCutoff.map M p =
      DiagonalCutoff.map M p ≫ lieCompletedMap k A M D p := by
  change lieLaurentMap k A M D p ≫ (completion k A M p).hom =
    (completion k A M p).hom ≫ lieCompletedMap k A M D p
  simp only [lieCompletedMap, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end ModuleCat.Algebra.Hochschild.Cartan.ProductAction
