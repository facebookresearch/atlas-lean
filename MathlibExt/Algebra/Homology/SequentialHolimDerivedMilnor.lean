/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialHolimHomologySequence
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialCohomologicalDimension
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialCoefficient

/-!
# The actual derived-limit Milnor row of a native sequential holim

The exact native five-object product-difference sequence gives a short exact
row R¹lim(Hⁱ K) → Hʲ(holim K) → lim(Hʲ K), where j=i+1. Its maps are the
original cokernel descent and kernel lift, transported through the earned
exact-product and actual derived-limit comparisons.

The row is natural for actual native tower holim maps and actual derived and
ordinary limit maps of the homology towers. Its edge retains every actual
native triangle-stage cohomology map. No epimorphism of the complex difference
or supplied Milnor isomorphism is required. The same coefficient hypotheses
give the actual higher-derived vanishing from degree two onward.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open HomologicalComplex Opposite

namespace CochainComplex.SequentialHolimDerivedMilnor

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)] [HasCountableProducts (CochainComplex C ℤ)]

abbrev rawComplex (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) : ShortComplex C :=
  exactSequenceFourShortComplex (SequentialHolimHomologySequence.sequence K i j h)
    (SequentialHolimHomologySequence.sequence_exact K i j h)

/-- The native outer cokernel is the original sequential homology difference cokernel. -/
def cokernelIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    cokernel (SequentialHolimHomologySequence.difference K i) ≅
      sequentialLimOne (sequentialHomologyTower K i) :=
  cokernel.mapIso (SequentialHolimHomologySequence.difference K i)
    (sequentialDifference (sequentialHomologyTower K i))
    (SequentialHolimHomologySequence.productIso K i)
    (SequentialHolimHomologySequence.productIso K i)
    (SequentialHolimHomologySequence.difference_productIso K i)

/-- The actual first-derived limit is the left endpoint of the native extraction. -/
def leftIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    SequentialCoefficient.derivedOne.obj (sequentialHomologyTower K i) ≅
      cokernel (SequentialHolimHomologySequence.difference K i) :=
  sequentialLimOneIsoRightDerived (sequentialHomologyTower K i) ≪≫ (cokernelIso K i).symm

/-- The native outer kernel is the actual ordinary limit of the current homology tower. -/
def rightIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (j : ℤ) :
    kernel (SequentialHolimHomologySequence.difference K j) ≅
      limit (sequentialHomologyTower K j) :=
  kernel.mapIso (SequentialHolimHomologySequence.difference K j)
    (sequentialDifference (sequentialHomologyTower K j))
    (SequentialHolimHomologySequence.productIso K j)
    (SequentialHolimHomologySequence.productIso K j)
    (SequentialHolimHomologySequence.difference_productIso K j) ≪≫
      (sequentialLimitKernelIso (sequentialHomologyTower K j)).symm

/-- The actual derived-limit injection into the native holim cohomology. -/
def injection (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    SequentialCoefficient.derivedOne.obj (sequentialHomologyTower K i) ⟶
      (sequentialHomotopyLimit K).homology j :=
  (leftIso K i).hom ≫ (rawComplex K i j h).f ≫
    (SequentialHolimHomologySequence.holimIso K j).hom

/-- The edge is the actual native kernel lift and chosen homology-tower limit map. -/
def edge (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    (sequentialHomotopyLimit K).homology j ⟶ limit (sequentialHomologyTower K j) :=
  (SequentialHolimHomologySequence.holimIso K j).inv ≫
    (rawComplex K i j h).g ≫ (rightIso K j).hom

theorem injection_edge_zero (K : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (i j : ℤ) (h : i + 1 = j) : injection K i j h ≫ edge K i j h = 0 := by
  have hm := (SequentialHolimHomologySequence.holimIso K j).hom_inv_id
  calc
    _ = (leftIso K i).hom ≫ (rawComplex K i j h).f ≫
        ((SequentialHolimHomologySequence.holimIso K j).hom ≫
          (SequentialHolimHomologySequence.holimIso K j).inv) ≫
        (rawComplex K i j h).g ≫ (rightIso K j).hom := by
      simp only [injection, edge, Category.assoc]
    _ = (leftIso K i).hom ≫ ((rawComplex K i j h).f ≫ (rawComplex K i j h).g) ≫
        (rightIso K j).hom := by rw [hm, Category.id_comp]; simp only [Category.assoc]
    _ = 0 := by rw [(rawComplex K i j h).zero, CategoryTheory.Limits.zero_comp,
      CategoryTheory.Limits.comp_zero]

def shortComplex (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) : ShortComplex C :=
  ShortComplex.mk (injection K i j h) (edge K i j h) (injection_edge_zero K i j h)

/-- All three coordinates come from native extraction and earned identifications. -/
def shortComplexIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    shortComplex K i j h ≅ rawComplex K i j h :=
  ShortComplex.isoMk (leftIso K i) (SequentialHolimHomologySequence.holimIso K j).symm
    (rightIso K j).symm (by
      simp only [shortComplex, injection, Iso.symm_hom, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]) (by
      simp only [shortComplex, edge, Iso.symm_hom, Category.assoc,
        Iso.hom_inv_id, Category.comp_id])

/-- The native holim Milnor row is short exact under the actual exact-product
and injective-resolution hypotheses, with no difference-epimorphism premise. -/
theorem shortExact (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    (shortComplex K i j h).ShortExact :=
  ShortComplex.shortExact_of_iso (shortComplexIso K i j h).symm
    (exactSequenceFourShortComplex_shortExact (SequentialHolimHomologySequence.sequence K i j h)
      (SequentialHolimHomologySequence.sequence_exact K i j h))

instance injection_mono (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    Mono (injection K i j h) := (shortExact K i j h).mono_f

instance edge_epi (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    Epi (edge K i j h) := (shortExact K i j h).epi_g

/-- The original actual quotient characterizes the injection by the original
native cochain-triangle boundary in exact-product coordinates. -/
@[reassoc]
theorem injection_projection (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    sequentialRightDerivedOneπ (sequentialHomologyTower K i) ≫ injection K i j h =
      (sequentialProductHomologyIso K i).inv ≫ SequentialHolimHomologySequence.boundary K i j h := by
  have hπ : sequentialRightDerivedOneπ (sequentialHomologyTower K i) ≫ (leftIso K i).hom =
      (SequentialHolimHomologySequence.productIso K i).inv ≫
        cokernel.π (SequentialHolimHomologySequence.difference K i) := by
    simp only [sequentialRightDerivedOneπ, leftIso, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id_assoc]
    simp only [sequentialLimOneπ, cokernelIso, cokernel.mapIso_inv, cokernel.map,
      cokernel.π_desc]
  have hr : cokernel.π (SequentialHolimHomologySequence.difference K i) ≫
      (rawComplex K i j h).f = SequentialHolimHomologySequence.connecting K i j h :=
    exactSequenceFourShortComplex_π_f (SequentialHolimHomologySequence.sequence K i j h)
      (SequentialHolimHomologySequence.sequence_exact K i j h)
  have hr_post : cokernel.π (SequentialHolimHomologySequence.difference K i) ≫
      (rawComplex K i j h).f ≫ (SequentialHolimHomologySequence.holimIso K j).hom =
      SequentialHolimHomologySequence.connecting K i j h ≫
        (SequentialHolimHomologySequence.holimIso K j).hom := by
    simpa only [Category.assoc] using congrArg
      (fun f => f ≫ (SequentialHolimHomologySequence.holimIso K j).hom) hr
  rw [injection, ← Category.assoc, hπ, Category.assoc, hr_post,
    SequentialHolimHomologySequence.connecting_holimIso]
  simp only [SequentialHolimHomologySequence.productIso, Iso.trans_inv,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The right-coordinate isomorphism retains the original kernel inclusion. -/
@[reassoc]
theorem rightIso_toProduct (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (j : ℤ) :
    (rightIso K j).hom ≫ sequentialLimitToProduct (sequentialHomologyTower K j) =
      kernel.ι (SequentialHolimHomologySequence.difference K j) ≫
        (SequentialHolimHomologySequence.productIso K j).hom := by
  rw [rightIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    sequentialLimitKernelIso_inv_comp_toProduct]
  simp only [kernel.mapIso_hom, kernel.map, kernel.lift_ι]

/-- The actual edge retains the original native triangle projection on cohomology. -/
@[reassoc]
theorem edge_toProduct (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    edge K i j h ≫ sequentialLimitToProduct (sequentialHomologyTower K j) =
      homologyMap (SequentialHolimTriangles.projection K) j ≫ (sequentialProductHomologyIso K j).hom := by
  have hr : (rawComplex K i j h).g ≫
      kernel.ι (SequentialHolimHomologySequence.difference K j) =
        SequentialHolimHomologySequence.projection K j :=
    exactSequenceFourShortComplex_g_ι (SequentialHolimHomologySequence.sequence K i j h)
      (SequentialHolimHomologySequence.sequence_exact K i j h)
  have hr_post : (rawComplex K i j h).g ≫
      kernel.ι (SequentialHolimHomologySequence.difference K j) ≫
        (SequentialHolimHomologySequence.productIso K j).hom =
      SequentialHolimHomologySequence.projection K j ≫
        (SequentialHolimHomologySequence.productIso K j).hom := by
    simpa only [Category.assoc] using congrArg
      (fun f => f ≫ (SequentialHolimHomologySequence.productIso K j).hom) hr
  rw [edge, Category.assoc, rightIso_toProduct, hr_post,
    SequentialHolimHomologySequence.projection_productIso]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Every stage value of the actual edge is the actual native stage homology map. -/
@[reassoc]
theorem edge_projection (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) (n : ℕ) :
    edge K i j h ≫ limit.π (sequentialHomologyTower K j) (op n) =
      homologyMap (SequentialHolimTriangles.stage K n) j := by
  calc
    _ = edge K i j h ≫ sequentialLimitToProduct (sequentialHomologyTower K j) ≫
        Pi.π (fun n : ℕ => (sequentialHomologyTower K j).obj (op n)) n := by
      rw [sequentialLimitToProduct_π]
    _ = homologyMap (SequentialHolimTriangles.projection K) j ≫
        (sequentialProductHomologyIso K j).hom ≫
          Pi.π (fun n : ℕ => (sequentialHomologyTower K j).obj (op n)) n := by rw [edge_toProduct_assoc]
    _ = _ := by rw [sequentialProductHomologyIso_hom_π, ← homologyMap_comp]; rfl

@[reassoc]
theorem productHomologyIso_inv_naturality {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ}
    (a : K ⟶ L) (i : ℤ) :
    sequentialProductMap (sequentialHomologyTowerMap a i) ≫ (sequentialProductHomologyIso L i).inv =
      (sequentialProductHomologyIso K i).inv ≫ homologyMap (sequentialProductMap a) i := by
  apply (cancel_mono (sequentialProductHomologyIso L i).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    SequentialHolimHomologySequence.productHomologyIso_naturality, Iso.inv_hom_id_assoc]

/-- The actual derived map of the preceding homology tower commutes with the
injection and the actual native holim cohomology map. -/
@[reassoc]
theorem injection_naturality {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L)
    (i j : ℤ) (h : i + 1 = j) :
    SequentialCoefficient.derivedOne.map (sequentialHomologyTowerMap a i) ≫ injection L i j h =
      injection K i j h ≫ homologyMap (sequentialHomotopyLimitMap a) j := by
  apply (cancel_epi (sequentialRightDerivedOneπ (sequentialHomologyTower K i))).1
  calc
    _ = sequentialProductMap (sequentialHomologyTowerMap a i) ≫
        sequentialRightDerivedOneπ (sequentialHomologyTower L i) ≫ injection L i j h := by
      rw [← Category.assoc, ← sequentialRightDerivedOneπ_naturality, Category.assoc]
    _ = (sequentialProductHomologyIso K i).inv ≫ homologyMap (sequentialProductMap a) i ≫
        SequentialHolimHomologySequence.boundary L i j h := by
      rw [injection_projection, ← Category.assoc, productHomologyIso_inv_naturality, Category.assoc]
    _ = (sequentialProductHomologyIso K i).inv ≫ SequentialHolimHomologySequence.boundary K i j h ≫
        homologyMap (sequentialHomotopyLimitMap a) j := by
      rw [SequentialHolimHomologySequence.boundary_naturality]
    _ = _ := by rw [injection_projection_assoc]

/-- The actual ordinary limit map of the current homology tower commutes with
the actual native holim edge. -/
@[reassoc]
theorem edge_naturality {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L)
    (i j : ℤ) (h : i + 1 = j) :
    homologyMap (sequentialHomotopyLimitMap a) j ≫ edge L i j h =
      edge K i j h ≫ limMap (sequentialHomologyTowerMap a j) := by
  apply limit.hom_ext
  intro n
  rw [Category.assoc, edge_projection, Category.assoc, limMap_π, ← Category.assoc,
    edge_projection, ← homologyMap_comp, ← homologyMap_comp,
    SequentialHolimTriangles.stage_naturality]

/-- The actual natural morphism of the native derived-limit Milnor rows. -/
def map {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L)
    (i j : ℤ) (h : i + 1 = j) : shortComplex K i j h ⟶ shortComplex L i j h where
  τ₁ := SequentialCoefficient.derivedOne.map (sequentialHomologyTowerMap a i)
  τ₂ := homologyMap (sequentialHomotopyLimitMap a) j
  τ₃ := limMap (sequentialHomologyTowerMap a j)
  comm₁₂ := injection_naturality a i j h
  comm₂₃ := edge_naturality a i j h

/-- Identity is retained at the actual derived, native holim-homology and
ordinary homology-limit endpoints. -/
@[simp]
theorem map_id (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    map (𝟙 K) i j h = 𝟙 (shortComplex K i j h) := by
  ext
  · change (((whiskeringRight ℕᵒᵖ (CochainComplex C ℤ) C).obj
      (homologyFunctor C (ComplexShape.up ℤ) i) ⋙ SequentialCoefficient.derivedOne).map (𝟙 K)) = 𝟙 _
    exact Functor.map_id _ _
  · change ((sequentialHomotopyLimitFunctor (C := C) ⋙
      homologyFunctor C (ComplexShape.up ℤ) j).map (𝟙 K)) = 𝟙 _
    exact Functor.map_id _ _
  · change (((whiskeringRight ℕᵒᵖ (CochainComplex C ℤ) C).obj
      (homologyFunctor C (ComplexShape.up ℤ) j) ⋙ lim (J := ℕᵒᵖ) (C := C)).map (𝟙 K)) = 𝟙 _
    exact Functor.map_id _ _

/-- Composition is retained by the same three actual endpoint functors. -/
@[reassoc]
theorem map_comp {K L M : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L) (b : L ⟶ M)
    (i j : ℤ) (h : i + 1 = j) :
    map (a ≫ b) i j h = map a i j h ≫ map b i j h := by
  ext
  · change (((whiskeringRight ℕᵒᵖ (CochainComplex C ℤ) C).obj
      (homologyFunctor C (ComplexShape.up ℤ) i) ⋙ SequentialCoefficient.derivedOne).map (a ≫ b)) =
      _ ≫ _
    exact Functor.map_comp _ _ _
  · change ((sequentialHomotopyLimitFunctor (C := C) ⋙
      homologyFunctor C (ComplexShape.up ℤ) j).map (a ≫ b)) = _ ≫ _
    exact Functor.map_comp _ _ _
  · change (((whiskeringRight ℕᵒᵖ (CochainComplex C ℤ) C).obj
      (homologyFunctor C (ComplexShape.up ℤ) j) ⋙ lim (J := ℕᵒᵖ) (C := C)).map (a ≫ b)) = _ ≫ _
    exact Functor.map_comp _ _ _

/-- The naturally constructed native holim Milnor rows form an actual
functor on strict countable towers of complexes. -/
def functor (i j : ℤ) (h : i + 1 = j) : (ℕᵒᵖ ⥤ CochainComplex C ℤ) ⥤ ShortComplex C where
  obj K := shortComplex K i j h
  map a := map a i j h
  map_id K := map_id K i j h
  map_comp a b := map_comp a b i j h

/-- The actual phantom object, the kernel of the native homology-limit edge,
is canonically the actual first-derived preceding homology limit. -/
def phantomIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    SequentialCoefficient.derivedOne.obj (sequentialHomologyTower K i) ≅ kernel (edge K i j h) :=
  IsLimit.conePointUniqueUpToIso ((shortExact K i j h).exact.fIsKernel)
    (kernelIsKernel (edge K i j h))

/-- Its inclusion is the actual native Milnor injection. -/
@[reassoc]
theorem phantomIso_hom_ι (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    (phantomIso K i j h).hom ≫ kernel.ι (edge K i j h) = injection K i j h :=
  IsLimit.conePointUniqueUpToIso_hom_comp ((shortExact K i j h).exact.fIsKernel)
    (kernelIsKernel (edge K i j h)) WalkingParallelPair.zero

/-- A morphism into native holim cohomology is invisible at every actual stage
precisely when its actual homology-limit edge is zero. -/
theorem edge_zero_iff_stages (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j)
    {X : C} (x : X ⟶ (sequentialHomotopyLimit K).homology j) :
    x ≫ edge K i j h = 0 ↔ ∀ n : ℕ, x ≫ homologyMap (SequentialHolimTriangles.stage K n) j = 0 := by
  constructor
  · intro hx n
    have hh := congrArg (fun f => f ≫ limit.π (sequentialHomologyTower K j) (op n)) hx
    simpa only [Category.assoc, edge_projection, CategoryTheory.Limits.zero_comp] using hh
  · intro hx
    apply limit.hom_ext
    intro n
    rw [Category.assoc, edge_projection, CategoryTheory.Limits.zero_comp]
    exact hx n.unop

/-- Actual native holim maps induce the actual kernel map on phantom objects. -/
def phantomMap {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L)
    (i j : ℤ) (h : i + 1 = j) : kernel (edge K i j h) ⟶ kernel (edge L i j h) :=
  kernel.map (edge K i j h) (edge L i j h) (homologyMap (sequentialHomotopyLimitMap a) j)
    (limMap (sequentialHomologyTowerMap a j)) (edge_naturality a i j h).symm

/-- The phantom-object identification retains the actual derived and native
kernel maps under strict tower morphisms. -/
@[reassoc]
theorem phantomIso_naturality {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L)
    (i j : ℤ) (h : i + 1 = j) :
    SequentialCoefficient.derivedOne.map (sequentialHomologyTowerMap a i) ≫ (phantomIso L i j h).hom =
      (phantomIso K i j h).hom ≫ phantomMap a i j h := by
  apply (cancel_mono (kernel.ι (edge L i j h))).1
  rw [Category.assoc, phantomIso_hom_ι, phantomMap, Category.assoc, kernel.map,
    kernel.lift_ι, phantomIso_hom_ι_assoc, injection_naturality]

/-- The actual countable-tower derived functor has no higher homology-tower
endpoint beyond degree one. This reuses its original injective-resolution proof. -/
theorem higher_homologyTower_isZero (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) (p : ℕ) :
    IsZero (((lim (J := ℕᵒᵖ) (C := C)).rightDerived (p + 2)).obj (sequentialHomologyTower K i)) :=
  sequentialRightDerivedHigher_isZero (sequentialHomologyTower K i) p

end CochainComplex.SequentialHolimDerivedMilnor
