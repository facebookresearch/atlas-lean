/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.GradedHomology.ZeroDifferential
public import MathlibExt.Algebra.Homology.GradedHomology.Koszul
public import Mathlib.CategoryTheory.Monoidal.Comon_

/-!
# Homology coalgebras from zero-differential chain comonoids

The zero-differential category is monoidal, and its canonical graded homology
functor is strong monoidal by the structural zero-differential comparison.
The native comonoid transport therefore gives a graded homology comonoid from
every zero-differential chain comonoid. Its coproduct is the chain coproduct on
homology followed by the actual tensorator inverse; its counit uses the inverse
unit comparison. Neither flatness nor a Künneth-isomorphism premise is supplied.

Comonoid maps and chosen unit-to-complex maps are transported functorially.
The category object and morphism universes remain independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v

namespace HomologicalComplex.HomologyCoalgebra.ZeroDifferential

variable {V : Type u} [Category.{v} V] [Preadditive V]
  [CategoryWithHomology V] [HasZeroObject V] [HasFiniteColimits V]
  [MonoidalCategory V] [MonoidalPreadditive V]
  [∀ X : V, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : V, PreservesFiniteColimits (tensorRight X)]

local notation "Ch" => ChainComplex V ℕ
local notation "Gr" => GradedObject ℕ V
local notation "c" => ComplexShape.down ℕ
local notation "Z" => HomologicalComplex.ZeroDifferential.Complexes V c
local notation "F" => HomologicalComplex.ZeroDifferential.homologyFunctor V c
local notation "H" => GradedHomology.homologyFunctor (V := V)

omit [CategoryWithHomology V] in
/-- Regard an actual zero-differential chain comonoid as a comonoid in the
zero-differential full subcategory, retaining its original coproduct and counit. -/
def lift (C : Ch) [ComonObj C] (hC : HomologicalComplex.ZeroDifferential C) : Comon Z := by
  let X : Z := ⟨C, hC⟩
  letI : ComonObj X :=
    { counit := ObjectProperty.homMk ε[C]
      comul := ObjectProperty.homMk Δ[C]
      counit_comul := by
        apply ObjectProperty.hom_ext
        change Δ[C] ≫ ε[C] ▷ C = (λ_ C).inv
        exact ComonObj.counit_comul C
      comul_counit := by
        apply ObjectProperty.hom_ext
        change Δ[C] ≫ C ◁ ε[C] = (ρ_ C).inv
        exact ComonObj.comul_counit C
      comul_assoc := by
        apply ObjectProperty.hom_ext
        change Δ[C] ≫ C ◁ Δ[C] = Δ[C] ≫ Δ[C] ▷ C ≫ (α_ C C C).hom
        exact ComonObj.comul_assoc C }
  exact { X := X }

omit [CategoryWithHomology V] in
/-- A comonoid map between zero-differential complexes lifts to the full
subcategory without adding compatibility equations beyond those of that map. -/
def liftMap {C D : Ch} [ComonObj C] [ComonObj D]
    (hC : HomologicalComplex.ZeroDifferential C) (hD : HomologicalComplex.ZeroDifferential D)
    (f : C ⟶ D) [IsComonHom f] : lift C hC ⟶ lift D hD := by
  let f' : (lift C hC).X ⟶ (lift D hD).X := ObjectProperty.homMk f
  let _ : IsComonHom f' :=
    { hom_counit := by
        apply ObjectProperty.hom_ext
        change f ≫ ε[D] = ε[C]
        exact IsComonHom.hom_counit f
      hom_comul := by
        apply ObjectProperty.hom_ext
        change f ≫ Δ[D] = Δ[C] ≫ (f ⊗ₘ f)
        exact IsComonHom.hom_comul f }
  exact { hom := f' }

/-- Apply the actual restricted strong homology functor to comonoids using
the native monoidal-functor comonoid construction. -/
def comonFunctor : Comon Z ⥤ Comon Gr := F.mapComon

/-- The graded homology comonoid of an actual zero-differential chain comonoid. -/
def homologyComon (C : Ch) [ComonObj C] (hC : HomologicalComplex.ZeroDifferential C) :
    Comon Gr := comonFunctor.obj (lift C hC)

/-- The native comonoid structure obtained on the graded homology object. -/
def comonObj (C : Ch) [ComonObj C] (hC : HomologicalComplex.ZeroDifferential C) :
    ComonObj (H.obj C) := (homologyComon C hC).comon

/-- Transport a chain comonoid map to the constructed graded homology comonoids. -/
def homologyMap {C D : Ch} [ComonObj C] [ComonObj D]
    (hC : HomologicalComplex.ZeroDifferential C) (hD : HomologicalComplex.ZeroDifferential D)
    (f : C ⟶ D) [IsComonHom f] : homologyComon C hC ⟶ homologyComon D hD :=
  comonFunctor.map (liftMap hC hD f)

/-- The underlying transported comonoid map is the original graded homology map. -/
theorem homologyMap_hom {C D : Ch} [ComonObj C] [ComonObj D]
    (hC : HomologicalComplex.ZeroDifferential C) (hD : HomologicalComplex.ZeroDifferential D)
    (f : C ⟶ D) [IsComonHom f] : (homologyMap hC hD f).hom = H.map f := rfl

/-- The transported homology coproduct is the chain coproduct on homology
followed by the derived zero-differential tensorator inverse. -/
def comul (C : Ch) [ComonObj C] (hC : HomologicalComplex.ZeroDifferential C) :
    H.obj C ⟶ H.obj C ⊗ H.obj C :=
  @ComonObj.comul _ _ _ (H.obj C) (comonObj C hC)

/-- The homology counit is the chain counit on homology followed by the
inverse scalar-unit homology comparison. Its definition requires no zero-differential premise. -/
def counit (C : Ch) [ComonObj C] : H.obj C ⟶ 𝟙_ Gr :=
  H.map ε[C] ≫ (GradedHomology.unitIso (V := V)).inv

/-- The explicit native tensorator inverse computes the constructed coproduct. -/
theorem comul_eq (C : Ch) [ComonObj C] (hC : HomologicalComplex.ZeroDifferential C) :
    comul C hC = H.map Δ[C] ≫
      (HomologicalComplex.ZeroDifferential.tensoratorIso hC hC).inv := by
  change H.map Δ[C] ≫ Functor.OplaxMonoidal.δ F ⟨C, hC⟩ ⟨C, hC⟩ = _
  rw [HomologicalComplex.ZeroDifferential.homologyFunctor_δ]

/-- The constructed native counit is the declared inverse-unit-comparison counit. -/
theorem comonObj_counit (C : Ch) [ComonObj C] (hC : HomologicalComplex.ZeroDifferential C) :
    @ComonObj.counit _ _ _ (H.obj C) (comonObj C hC) = counit C := by
  change H.map ε[C] ≫ Functor.OplaxMonoidal.η F = _
  rw [HomologicalComplex.ZeroDifferential.homologyFunctor_η]
  rfl

/-- Applying the canonical tensorator to the homology coproduct recovers
the original chain coproduct on homology. -/
@[reassoc]
theorem comul_tensorator (C : Ch) [ComonObj C]
    (hC : HomologicalComplex.ZeroDifferential C) :
    comul C hC ≫ GradedHomology.tensorator C C = H.map Δ[C] := by
  rw [comul_eq, Category.assoc,
    ← HomologicalComplex.ZeroDifferential.tensoratorIso_hom hC hC,
    Iso.inv_hom_id, Category.comp_id]

/-- Applying the graded scalar-unit map after the homology counit recovers
the chain counit on homology. -/
@[reassoc]
theorem counit_unitMap (C : Ch) [ComonObj C] :
    counit C ≫ GradedHomology.unitMap (V := V) = H.map ε[C] := by
  rw [counit, GradedHomology.unitMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The constructed homology coproduct satisfies the left counit identity. -/
theorem counit_comul (C : Ch) [ComonObj C] (hC : HomologicalComplex.ZeroDifferential C) :
    comul C hC ≫ counit C ▷ H.obj C = (λ_ (H.obj C)).inv := by
  letI : ComonObj (H.obj C) := comonObj C hC
  rw [← comonObj_counit C hC]
  exact ComonObj.counit_comul (H.obj C)

/-- The constructed homology coproduct satisfies the right counit identity. -/
theorem comul_counit (C : Ch) [ComonObj C] (hC : HomologicalComplex.ZeroDifferential C) :
    comul C hC ≫ H.obj C ◁ counit C = (ρ_ (H.obj C)).inv := by
  letI : ComonObj (H.obj C) := comonObj C hC
  rw [← comonObj_counit C hC]
  exact ComonObj.comul_counit (H.obj C)

/-- The constructed homology coproduct is coassociative with the native graded associator. -/
theorem comul_assoc (C : Ch) [ComonObj C] (hC : HomologicalComplex.ZeroDifferential C) :
    comul C hC ≫ H.obj C ◁ comul C hC =
      comul C hC ≫ comul C hC ▷ H.obj C ≫ (α_ (H.obj C) (H.obj C) (H.obj C)).hom := by
  letI : ComonObj (H.obj C) := comonObj C hC
  exact ComonObj.comul_assoc (H.obj C)

/-- Chain comonoid maps commute with the constructed homology counits. -/
@[reassoc]
theorem counit_naturality {C D : Ch} [ComonObj C] [ComonObj D]
    (f : C ⟶ D) [IsComonHom f] : H.map f ≫ counit D = counit C := by
  simp only [counit, Category.assoc, ← H.map_comp, IsComonHom.hom_counit]

/-- Chain comonoid maps commute with the constructed homology coproducts. -/
@[reassoc]
theorem comul_naturality {C D : Ch} [ComonObj C] [ComonObj D]
    (hC : HomologicalComplex.ZeroDifferential C) (hD : HomologicalComplex.ZeroDifferential D)
    (f : C ⟶ D) [IsComonHom f] :
    H.map f ≫ comul D hD = comul C hC ≫ (H.map f ⊗ₘ H.map f) := by
  letI : ComonObj (H.obj C) := comonObj C hC
  letI : ComonObj (H.obj D) := comonObj D hD
  have h := (homologyMap hC hD f).isComonHom_hom
  change IsComonHom (H.map f) at h
  let _ : IsComonHom (H.map f) := h
  exact IsComonHom.hom_comul (H.map f)

/-- A unit-to-complex map gives its canonical graded point through the scalar-unit
homology comparison. No comonoid-morphism hypothesis is needed to define the point. -/
def coaug (C : Ch) (η : 𝟙_ Ch ⟶ C) : 𝟙_ Gr ⟶ H.obj C :=
  GradedHomology.unitMap ≫ H.map η

/-- A chain map preserving two chosen unit maps preserves their canonical graded points. -/
@[reassoc]
theorem coaug_naturality {C D : Ch} (η : 𝟙_ Ch ⟶ C) (η' : 𝟙_ Ch ⟶ D)
    (f : C ⟶ D) (hη : η ≫ f = η') : coaug C η ≫ H.map f = coaug D η' := by
  rw [coaug, coaug, Category.assoc, ← H.map_comp, hη]

section Symmetry

variable [SymmetricCategory V]

/-- Cocommutativity for the signed chain interchange passes to the signed graded
interchange. The target sign on bidegree (p,q) is (-1)^(pq), not the unsigned swap. -/
theorem signed_cocommutative (C : Ch) [ComonObj C]
    (hC : HomologicalComplex.ZeroDifferential C)
    (hΔ : Δ[C] ≫ (koszulTensorBraidingIso C C).hom = Δ[C]) :
    comul C hC ≫ (GradedHomology.koszulSwap (H.obj C) (H.obj C)).hom = comul C hC := by
  let _ : IsIso (GradedHomology.tensorator C C) :=
    HomologicalComplex.ZeroDifferential.isIso_tensorator hC hC
  apply (cancel_mono (GradedHomology.tensorator C C)).mp
  rw [Category.assoc, ← GradedHomology.tensorator_braiding,
    comul_tensorator_assoc, comul_tensorator, ← H.map_comp, hΔ]

end Symmetry

end HomologicalComplex.HomologyCoalgebra.ZeroDifferential
