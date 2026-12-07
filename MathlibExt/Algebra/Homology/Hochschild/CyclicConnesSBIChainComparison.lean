/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesPrefixComparison
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Tactic

/-!
# The actual short-exact SBI comparison

The constructed prefix and full cyclic-Connes maps induce the actual cokernel
map between the two native short exact sequences. The native homology-sequence
boundary theorem gives their connecting-map square. The tail and ordinary
homology comparisons are earned from these actual maps, rather than assumed
as output isomorphisms.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "C" => ModuleCat.{max u v} k
local notation "c" => ComplexShape.down ℕ
local notation "K" => NonUnital.cyclicBicomplex k A
local notation "L" => (CyclicConnes.regularMixed k A).connesBicomplex
local notation "M" => CyclicConnes.regularMixed k A
local notation "D" => M.connesSBIPresentation

/-- The actual cokernel map supplied by the prefix/full comparison square. -/
def tailComparison :
    (alternatingSequence k A).X₃ ⟶ (regularSequence k A).X₃ :=
  cokernel.map (K.partialTotalι 1) (L.partialTotalι 0)
    (prefixProjection k A) (CyclicConnes.projection k A) (prefixProjection_ι k A).symm

/-- The actual short-complex comparison of the two original SBI sequences. -/
def sequenceComparison : alternatingSequence k A ⟶ regularSequence k A where
  τ₁ := prefixProjection k A
  τ₂ := CyclicConnes.projection k A
  τ₃ := tailComparison k A
  comm₁₂ := prefixProjection_ι k A
  comm₂₃ := (cokernel.π_map _ _ _ _ _).symm

/-- The two earned homotopy equivalences force the actual tail map to be a
quasi-isomorphism by the native short-exact homology-sequence theorem. -/
instance tailComparison_quasiIso : QuasiIso (tailComparison k A) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (sequenceComparison k A)
    (alternatingSequence_shortExact k A) (regularSequence_shortExact k A)
    (prefixHomotopyEquiv k A).quasiIso_hom
    (CyclicConnes.comparisonHomotopyEquiv k A).quasiIso_hom

/-- The actual native boundary comparison square. -/
@[reassoc]
theorem nativeBoundary_naturality (i j : ℕ) (hij : c.Rel i j) :
    (alternatingSequence_shortExact k A).δ i j hij ≫
        HomologicalComplex.homologyMap (prefixProjection k A) j =
      HomologicalComplex.homologyMap (tailComparison k A) i ≫
        (regularSequence_shortExact k A).δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality (sequenceComparison k A)
    (alternatingSequence_shortExact k A) (regularSequence_shortExact k A) i j hij

/-- The actual homology comparison of the two native tails. -/
def tailHomologyIso (n : ℕ) :
    (alternatingSequence k A).X₃.homology n ≅ (regularSequence k A).X₃.homology n :=
  asIso (HomologicalComplex.homologyMap (tailComparison k A) n)

/-- The prefix comparison followed by the native Connes first-column
isomorphism identifies actual alternating prefix homology with regular homology. -/
def prefixOrdinaryHomologyIso (n : ℕ) :
    (K.partialTotal 1).homology n ≅ M.underlying.homology n :=
  (prefixHomotopyEquiv k A).toHomologyIso n ≪≫
    (HomologicalComplex.homologyFunctor C c n).mapIso M.connesFirstColumnIso

/-- The actual native first-column comparison inverse agrees with the
homology of its original chain isomorphism. -/
theorem native_hIso_inv (n : ℕ) :
    (D.hIso n).inv = HomologicalComplex.homologyMap M.connesFirstColumnIso.hom n := by
  apply (cancel_mono (D.hIso n).hom).1
  rw [Iso.inv_hom_id]
  change 𝟙 _ = HomologicalComplex.homologyMap M.connesFirstColumnIso.hom n ≫
    HomologicalComplex.homologyMap M.connesFirstColumnIso.inv n
  rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
    HomologicalComplex.homologyMap_id]

/-- The actual tail comparison, native even Connes translation and full
cyclic comparison supply the alternating tail-to-cyclic homology isomorphism. -/
def alternatingTailHomologyIso (n : ℕ) :
    (alternatingSequence k A).X₃.homology (n + 2) ≅
      (CyclicConnes.alternatingTotal k A).homology n :=
  tailHomologyIso k A (n + 2) ≪≫ D.tailHomologyIso n ≪≫
    ((CyclicConnes.comparisonHomotopyEquiv k A).toHomologyIso n).symm

/-- The alternating SBI boundary uses its actual native short-exact connecting
map and the constructed prefix/tail comparisons. -/
def actualAlternatingBoundary (n : ℕ) :
    (CyclicConnes.alternatingTotal k A).homology n ⟶ M.underlying.homology (n + 1) :=
  (alternatingTailHomologyIso k A n).inv ≫
    (alternatingSequence_shortExact k A).δ (n + 2) (n + 1) rfl ≫
      (prefixOrdinaryHomologyIso k A (n + 1)).hom

/-- The actual SBI boundary square is the native connecting-map square
transported only through earned chain and tail comparisons. -/
@[reassoc]
theorem actualAlternatingBoundary_comparison (n : ℕ) :
    actualAlternatingBoundary k A n =
      ((CyclicConnes.comparisonHomotopyEquiv k A).toHomologyIso n).hom ≫ D.B n := by
  dsimp only [actualAlternatingBoundary, alternatingTailHomologyIso,
    prefixOrdinaryHomologyIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv]
  rw [Category.assoc, ← Category.assoc
    ((tailHomologyIso k A (n + 2)).inv),
    nativeBoundary_naturality, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [ConnesSBIPresentation.B, native_hIso_inv]
  rfl

/-- The actual alternating SBI inclusion is the homology of its original
prefix inclusion, calibrated by the constructed prefix homology comparison. -/
def actualAlternatingInclusion (n : ℕ) :
    M.underlying.homology n ⟶ (CyclicConnes.alternatingTotal k A).homology n :=
  (prefixOrdinaryHomologyIso k A n).inv ≫
    HomologicalComplex.homologyMap (K.partialTotalι 1) n

/-- The actual inclusion square retains the original column-zero ordinary model. -/
@[reassoc]
theorem actualAlternatingInclusion_comparison (n : ℕ) :
    actualAlternatingInclusion k A n ≫
        ((CyclicConnes.comparisonHomotopyEquiv k A).toHomologyIso n).hom = D.I n := by
  dsimp only [actualAlternatingInclusion, prefixOrdinaryHomologyIso, Iso.trans_inv]
  rw [Category.assoc, ← HomologicalComplex.homologyMap_comp,
    ← prefixProjection_ι, HomologicalComplex.homologyMap_comp,
    ← Category.assoc, Iso.inv_hom_id_assoc]
  change HomologicalComplex.homologyMap M.connesFirstColumnIso.inv n ≫
    HomologicalComplex.homologyMap (L.partialTotalι 0) n = D.I n
  rfl

/-- The native connecting-map square gives the consecutive SBI relation on
the actual alternating model. -/
@[reassoc (attr := simp)]
theorem actualAlternatingBoundary_inclusion (n : ℕ) :
    actualAlternatingBoundary k A n ≫ actualAlternatingInclusion k A (n + 1) = 0 := by
  apply (cancel_mono
    ((CyclicConnes.comparisonHomotopyEquiv k A).toHomologyIso (n + 1)).hom).1
  rw [Category.assoc, actualAlternatingInclusion_comparison,
    actualAlternatingBoundary_comparison, Category.assoc, D.B_comp_I, comp_zero, zero_comp]

/-- The actual prefix comparison becomes an isomorphism in the native homotopy category. -/
def prefixHomotopyCategoryIso :
    (HomotopyCategory.quotient C c).obj (K.partialTotal 1) ≅
      (HomotopyCategory.quotient C c).obj (L.partialTotal 0) :=
  HomotopyCategory.isoOfHomotopyEquiv (prefixHomotopyEquiv k A)

end ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison
