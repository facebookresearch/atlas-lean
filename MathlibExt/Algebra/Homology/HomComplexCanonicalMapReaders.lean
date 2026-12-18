/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.Map
public import MathlibExt.Algebra.Homology.HomComplexRepresentativeTransport
public import MathlibExt.Algebra.Homology.HomComplexCocycleTransport
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionHomComplexReaders

/-!
# Canonical Hom-complex maps of the original comparison readers

The public `HomComplex.map` and `mapLinear` already construct precomposition
and postcomposition on the full native Hom complex. The actual graded readers
are their exact component maps through the original source inverse and target
forward comparison. This also identifies the original right-derived reader
with that same canonical Hom-complex map in every integer degree.

No Hom-complex map, linear map or functor is reconstructed here. The
existing public maps and earned original computation maps are retained.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uA vA uC vC uD vD

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L K' L' : CochainComplex C ℤ}

/-- **The actual graded comparison reader is the existing canonical linear map.**

**Hypotheses.** Let `C` be preadditive with independent worlds, take actual
cochain isomorphisms `a : K ≅ K'`, `b : L ≅ L'` and a degree `n`
native cochain `z`. The previously constructed reader is the existing public
`mapLinear a.inv b.hom n` applied to the same original representative.

Source: derived here. -/
theorem transport_eq_mapLinear (a : K ≅ K') (b : L ≅ L') {n : ℤ}
    (z : Cochain K L n) : Cochain.transport a b z = mapLinear a.inv b.hom n z := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.transport_v, mapLinear_v]

/-- **The existing canonical Hom-complex map has the exact original reader component.**

**Hypotheses.** Let `C` be preadditive with independent worlds, take actual
cochain isomorphisms `a : K ≅ K'`, `b : L ≅ L'` and a degree `n`
native cochain `z`. Evaluation of the degree `n` component of the existing
public cochain map `HomComplex.map a.inv b.hom` is the same original reader.

Source: derived here. -/
theorem map_component_eq_transport (a : K ≅ K') (b : L ≅ L') {n : ℤ}
    (z : Cochain K L n) : ((map a.inv b.hom).f n) z = Cochain.transport a b z := by
  rw [map_f]
  change mapLinear a.inv b.hom n z = Cochain.transport a b z
  exact (transport_eq_mapLinear a b z).symm

/-- **The original cocycle representative is the actual canonical Hom-complex component.**

**Hypotheses.** Let `C` be preadditive with independent worlds, take actual
cochain isomorphisms `a : K ≅ K'`, `b : L ≅ L'` and a degree `n`
native cocycle `z`. Its transported underlying representative is the degree
`n` component of the existing public Hom-complex map on the original cochain.

Source: derived here. -/
theorem cocycle_transport_eq_map_component (a : K ≅ K') (b : L ≅ L') {n : ℤ}
    (z : Cocycle K L n) :
    (Cocycle.transport a b z : Cochain K' L' n) = ((map a.inv b.hom).f n) (z : Cochain K L n) := by
  rw [Cocycle.coe_transport, map_component_eq_transport]

end CochainComplex.HomComplex

namespace CategoryTheory.Functor

open CochainComplex.HomComplex

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {B : Type u} [Category.{v} B] [Preadditive B]
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}
  (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
  (T : C ⥤ CochainComplex B ℤ) [T.HasRightDerivedFunctor W₂]
  (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)

/-- **The original right-derived graded reader is the canonical Hom-complex map.**

**Hypotheses.** Use independent-world right-derived data, a preadditive
coefficient category `B`, actual weak replacements `u,v`, and a degree `n`
native cochain `z` between their coefficient models. The source inverse is
earned from right derivability. The original graded reader is the degree `n`
component of the already public Hom-complex map through that inverse and the
original forward target computation map. No canonical map factory is redeclared.

Source: derived here. -/
theorem totalRightDerivedResolutionCochainReader_eq_canonical_map
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) {n : ℤ}
    (z : Cochain (T.obj (Φ.functor.obj X)) (T.obj (Φ.functor.obj Y)) n) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    totalRightDerivedResolutionCochainReader Φ T L h X Y u hu v hv z =
      ((CochainComplex.HomComplex.map
        (inv (totalRightDerivedResolutionComparison T L W₂ u hu))
        (totalRightDerivedResolutionComparison T L W₂ v hv)).f n) z := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  exact (map_component_eq_transport
    (asIso (totalRightDerivedResolutionComparison T L W₂ u hu))
    (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)) z).symm

end CategoryTheory.Functor
