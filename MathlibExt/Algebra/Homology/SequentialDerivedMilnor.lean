/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialLimit
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialCoefficient
public import MathlibExt.Algebra.Homology.SequentialMilnor

/-!
# Milnor sequences with the actual derived-limit endpoint

The existing sequential Milnor construction retains its actual limit-complex
homology, injection and edge. The proved first-derived-limit comparison replaces
only its difference-cokernel presentation at the left endpoint. This gives a
short exact sequence whose left term is the actual right-derived inverse limit
of the preceding homology tower.

The construction is natural for actual tower morphisms, with the native derived
map at the left, homology of the actual limit map in the middle, and the actual
homology-tower limit map at the right. For an injective resolution tower, its
left injection is invertible and realizes the actual first derived limit as
degree-one homology of the same limit complex. No output isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace HomologicalComplex.SequentialDerivedMilnor

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]

/-- The actual first-derived inverse limit of a homology tower. -/
abbrev left (K : ℕᵒᵖ ⥤ HomologicalComplex C c) (i : ι) : C :=
  ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj (sequentialHomologyTower K i)

/-- The left endpoint comparison is the proved actual derived-limit/cokernel map. -/
def leftIso (K : ℕᵒᵖ ⥤ HomologicalComplex C c) (i : ι) :
    left K i ≅ sequentialLimOne (sequentialHomologyTower K i) :=
  sequentialLimOneIsoRightDerived (sequentialHomologyTower K i)

/-- The actual derived-limit Milnor injection. -/
def injection (K : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hK : Epi (sequentialDifference K)) (i j : ι) (hij : c.Rel i j) :
    left K i ⟶ (limit K).homology j :=
  (leftIso K i).hom ≫ sequentialMilnorInjection K hK i j hij

/-- The derived endpoint retains the original Milnor edge. -/
abbrev edge (K : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hK : Epi (sequentialDifference K)) (i j : ι) (hij : c.Rel i j) :
    (limit K).homology j ⟶ limit (sequentialHomologyTower K j) :=
  sequentialMilnorEdge K hK i j hij

/-- The actual product quotient computes the new named injection by the original
long-homology-sequence connecting map. -/
@[reassoc]
theorem injection_projection (K : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hK : Epi (sequentialDifference K)) (i j : ι) (hij : c.Rel i j) :
    sequentialRightDerivedOneπ (sequentialHomologyTower K i) ≫ injection K hK i j hij =
      (sequentialProductHomologyIso K i).inv ≫
        sequentialLimitHomologyBoundary K hK i j hij := by
  rw [sequentialRightDerivedOneπ, injection, Category.assoc]
  change sequentialLimOneπ (sequentialHomologyTower K i) ≫
    (sequentialLimOneIsoRightDerived (sequentialHomologyTower K i)).inv ≫
    (sequentialLimOneIsoRightDerived (sequentialHomologyTower K i)).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc, sequentialMilnorInjection_π]

/-- No second connecting map is introduced: the derived injection is the
original named injection after the actual left endpoint comparison. -/
theorem injection_eq_original (K : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hK : Epi (sequentialDifference K)) (i j : ι) (hij : c.Rel i j) :
    (leftIso K i).inv ≫ injection K hK i j hij =
      sequentialMilnorInjection K hK i j hij := by
  rw [injection, Iso.inv_hom_id_assoc]

/-- The edge still has the actual homology map of each stage projection. -/
@[reassoc]
theorem edge_projection (K : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hK : Epi (sequentialDifference K)) (i j : ι) (hij : c.Rel i j) (n : ℕ) :
    edge K hK i j hij ≫ limit.π (sequentialHomologyTower K j) (op n) =
      homologyMap (limit.π K (op n)) j :=
  sequentialMilnorEdge_π K hK i j hij n

/-- The actual derived injection followed by the original edge is zero. -/
theorem injection_edge_zero (K : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hK : Epi (sequentialDifference K)) (i j : ι) (hij : c.Rel i j) :
    injection K hK i j hij ≫ edge K hK i j hij = 0 := by
  rw [injection, Category.assoc, sequentialMilnorInjection_comp_edge,
    CategoryTheory.Limits.comp_zero]

/-- The actual derived-limit Milnor short complex. -/
def shortComplex (K : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hK : Epi (sequentialDifference K)) (i j : ι) (hij : c.Rel i j) : ShortComplex C :=
  ShortComplex.mk (injection K hK i j hij) (edge K hK i j hij)
    (injection_edge_zero K hK i j hij)

/-- Its whole comparison with the original sequence changes only the left
presentation. All three component maps are literal. -/
def shortComplexIso (K : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hK : Epi (sequentialDifference K)) (i j : ι) (hij : c.Rel i j) :
    shortComplex K hK i j hij ≅ sequentialMilnorShortComplex K hK i j hij :=
  ShortComplex.isoMk (leftIso K i) (Iso.refl _) (Iso.refl _) (by
    change (leftIso K i).hom ≫ sequentialMilnorInjection K hK i j hij =
      injection K hK i j hij ≫ 𝟙 _
    rw [Category.comp_id]; rfl) (by
    change 𝟙 _ ≫ sequentialMilnorEdge K hK i j hij = edge K hK i j hij ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id])

/-- The derived-limit Milnor sequence is short exact under the original
exact-products and actual difference-epimorphism hypotheses. -/
theorem shortComplex_shortExact (K : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hK : Epi (sequentialDifference K)) (i j : ι) (hij : c.Rel i j) :
    (shortComplex K hK i j hij).ShortExact :=
  ShortComplex.shortExact_of_iso (shortComplexIso K hK i j hij).symm
    (sequentialMilnorShortComplex_shortExact K hK i j hij)

theorem injection_mono (K : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hK : Epi (sequentialDifference K)) (i j : ι) (hij : c.Rel i j) :
    Mono (injection K hK i j hij) :=
  (shortComplex_shortExact K hK i j hij).mono_f

theorem edge_epi (K : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hK : Epi (sequentialDifference K)) (i j : ι) (hij : c.Rel i j) :
    Epi (edge K hK i j hij) :=
  (shortComplex_shortExact K hK i j hij).epi_g

/-- Naturality fixes the actual right-derived map, not a selected map between
abstract models of the left term. -/
@[reassoc]
theorem injection_naturality {K L : ℕᵒᵖ ⥤ HomologicalComplex C c}
    (hK : Epi (sequentialDifference K)) (hL : Epi (sequentialDifference L))
    (α : K ⟶ L) (i j : ι) (hij : c.Rel i j) :
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map (sequentialHomologyTowerMap α i) ≫
        injection L hL i j hij =
      injection K hK i j hij ≫ homologyMap (limMap α) j := by
  rw [injection, injection, ← Category.assoc,
    sequentialLimOneIsoRightDerived_naturality, Category.assoc,
    sequentialMilnorInjection_naturality]

/-- The original named edge is natural under the same actual tower map. -/
@[reassoc]
theorem edge_naturality {K L : ℕᵒᵖ ⥤ HomologicalComplex C c}
    (hK : Epi (sequentialDifference K)) (hL : Epi (sequentialDifference L))
    (α : K ⟶ L) (i j : ι) (hij : c.Rel i j) :
    homologyMap (limMap α) j ≫ edge L hL i j hij =
      edge K hK i j hij ≫ limMap (sequentialHomologyTowerMap α j) :=
  sequentialMilnorEdge_naturality hK hL α i j hij

/-- The actual natural morphism of derived-limit Milnor sequences. -/
def map {K L : ℕᵒᵖ ⥤ HomologicalComplex C c}
    (hK : Epi (sequentialDifference K)) (hL : Epi (sequentialDifference L))
    (α : K ⟶ L) (i j : ι) (hij : c.Rel i j) :
    shortComplex K hK i j hij ⟶ shortComplex L hL i j hij where
  τ₁ := ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map (sequentialHomologyTowerMap α i)
  τ₂ := homologyMap (limMap α) j
  τ₃ := limMap (sequentialHomologyTowerMap α j)
  comm₁₂ := injection_naturality hK hL α i j hij
  comm₂₃ := edge_naturality hK hL α i j hij

@[simp]
theorem map_τ₁ {K L : ℕᵒᵖ ⥤ HomologicalComplex C c}
    (hK : Epi (sequentialDifference K)) (hL : Epi (sequentialDifference L))
    (α : K ⟶ L) (i j : ι) (hij : c.Rel i j) :
    (map hK hL α i j hij).τ₁ =
      ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map (sequentialHomologyTowerMap α i) := rfl

@[simp]
theorem map_τ₂ {K L : ℕᵒᵖ ⥤ HomologicalComplex C c}
    (hK : Epi (sequentialDifference K)) (hL : Epi (sequentialDifference L))
    (α : K ⟶ L) (i j : ι) (hij : c.Rel i j) :
    (map hK hL α i j hij).τ₂ = homologyMap (limMap α) j := rfl

@[simp]
theorem map_τ₃ {K L : ℕᵒᵖ ⥤ HomologicalComplex C c}
    (hK : Epi (sequentialDifference K)) (hL : Epi (sequentialDifference L))
    (α : K ⟶ L) (i j : ι) (hij : c.Rel i j) :
    (map hK hL α i j hij).τ₃ = limMap (sequentialHomologyTowerMap α j) := rfl

/-- The comparison of the whole rows is natural with its three original maps. -/
@[reassoc]
theorem shortComplexIso_naturality {K L : ℕᵒᵖ ⥤ HomologicalComplex C c}
    (hK : Epi (sequentialDifference K)) (hL : Epi (sequentialDifference L))
    (α : K ⟶ L) (i j : ι) (hij : c.Rel i j) :
    map hK hL α i j hij ≫ (shortComplexIso L hL i j hij).hom =
      (shortComplexIso K hK i j hij).hom ≫
        sequentialMilnorShortComplexMap hK hL α i j hij := by
  ext
  · exact sequentialLimOneIsoRightDerived_naturality (sequentialHomologyTowerMap α i)
  · simp only [ShortComplex.comp_τ₂, ShortComplex.isoMk_hom_τ₂, Iso.refl_hom,
      Category.comp_id, Category.id_comp, sequentialMilnorShortComplexMap_τ₂]; rfl
  · simp only [ShortComplex.comp_τ₃, ShortComplex.isoMk_hom_τ₃, Iso.refl_hom,
      Category.comp_id, Category.id_comp, sequentialMilnorShortComplexMap_τ₃]; rfl

/-- Every component of an identity tower map is the actual identity. -/
@[simp]
theorem map_id (K : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hK : Epi (sequentialDifference K)) (i j : ι) (hij : c.Rel i j) :
    map hK hK (𝟙 K) i j hij = 𝟙 (shortComplex K hK i j hij) := by
  apply (cancel_mono (shortComplexIso K hK i j hij).hom).1
  rw [shortComplexIso_naturality, sequentialMilnorShortComplexMap_id,
    Category.comp_id, Category.id_comp]

/-- Composition is the actual native derived, limit-homology and tower-limit
composition at the three endpoints. -/
@[reassoc]
theorem map_comp {K L M : ℕᵒᵖ ⥤ HomologicalComplex C c}
    (hK : Epi (sequentialDifference K)) (hL : Epi (sequentialDifference L))
    (hM : Epi (sequentialDifference M)) (α : K ⟶ L) (β : L ⟶ M)
    (i j : ι) (hij : c.Rel i j) :
    map hK hM (α ≫ β) i j hij = map hK hL α i j hij ≫ map hL hM β i j hij := by
  apply (cancel_mono (shortComplexIso M hM i j hij).hom).1
  rw [shortComplexIso_naturality, sequentialMilnorShortComplexMap_comp]
  calc
    _ = map hK hL α i j hij ≫ (shortComplexIso L hL i j hij).hom ≫
        sequentialMilnorShortComplexMap hL hM β i j hij := by
      rw [shortComplexIso_naturality_assoc]
    _ = _ := by
      rw [← shortComplexIso_naturality]
      simp only [Category.assoc]

/-- Homology tower maps preserve the actual addition of coefficient maps. -/
theorem homologyTowerMap_add {K L : ℕᵒᵖ ⥤ HomologicalComplex C c}
    (α β : K ⟶ L) (i : ι) :
    sequentialHomologyTowerMap (α + β) i =
      sequentialHomologyTowerMap α i + sequentialHomologyTowerMap β i := by
  ext n
  change (homologyFunctor C c i).map (α.app n + β.app n) = _
  exact Functor.map_add _ _ _

/-- Zero tower maps induce zero maps at all three actual Milnor endpoints. -/
@[simp]
theorem map_zero {K L : ℕᵒᵖ ⥤ HomologicalComplex C c}
    (hK : Epi (sequentialDifference K)) (hL : Epi (sequentialDifference L))
    (i j : ι) (hij : c.Rel i j) :
    map hK hL (0 : K ⟶ L) i j hij = 0 := by
  ext
  · change ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map
      (sequentialHomologyTowerMap (0 : K ⟶ L) i) = 0
    have ht : sequentialHomologyTowerMap (0 : K ⟶ L) i = 0 := by
      ext n
      change (homologyFunctor C c i).map (0 : K.obj n ⟶ L.obj n) = 0
      exact Functor.map_zero _
    rw [ht, Functor.map_zero]
  · change (homologyFunctor C c j).map
      ((lim (J := ℕᵒᵖ) (C := HomologicalComplex C c)).map (0 : K ⟶ L)) = 0
    rw [Functor.map_zero, Functor.map_zero]
  · change (lim (J := ℕᵒᵖ) (C := C)).map
      (sequentialHomologyTowerMap (0 : K ⟶ L) j) = 0
    have ht : sequentialHomologyTowerMap (0 : K ⟶ L) j = 0 := by
      ext n
      change (homologyFunctor C c j).map (0 : K.obj n ⟶ L.obj n) = 0
      exact Functor.map_zero _
    rw [ht, Functor.map_zero]

/-- Addition of coefficient maps is retained by the actual derived sequence map. -/
theorem map_add {K L : ℕᵒᵖ ⥤ HomologicalComplex C c}
    (hK : Epi (sequentialDifference K)) (hL : Epi (sequentialDifference L))
    (α β : K ⟶ L) (i j : ι) (hij : c.Rel i j) :
    map hK hL (α + β) i j hij = map hK hL α i j hij + map hK hL β i j hij := by
  ext
  · change ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map
      (sequentialHomologyTowerMap (α + β) i) = _
    rw [homologyTowerMap_add, Functor.map_add]
  · change (homologyFunctor C c j).map
      ((lim (J := ℕᵒᵖ) (C := HomologicalComplex C c)).map (α + β)) = _
    rw [Functor.map_add, Functor.map_add]
  · change (lim (J := ℕᵒᵖ) (C := C)).map
      (sequentialHomologyTowerMap (α + β) j) = _
    rw [homologyTowerMap_add, Functor.map_add]

/-- Natural-number coefficient scaling is computed by repeated addition of
the actual tower map, with no replacement endpoint map. -/
theorem map_nsmul {K L : ℕᵒᵖ ⥤ HomologicalComplex C c}
    (hK : Epi (sequentialDifference K)) (hL : Epi (sequentialDifference L))
    (n : ℕ) (α : K ⟶ L) (i j : ι) (hij : c.Rel i j) :
    map hK hL (n • α) i j hij = n • map hK hL α i j hij := by
  induction n with
  | zero => simp only [zero_nsmul, map_zero]
  | succ n hn => rw [succ_nsmul, map_add, hn, succ_nsmul]

/-- The endomorphism coefficient n on a tower acts by n on the entire
derived-limit Milnor row. -/
theorem map_scalar_identity (K : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hK : Epi (sequentialDifference K)) (n : ℕ) (i j : ι) (hij : c.Rel i j) :
    map hK hK (n • (𝟙 K)) i j hij = n • 𝟙 (shortComplex K hK i j hij) := by
  rw [map_nsmul, map_id]

section Resolution

open CategoryTheory.InverseTower

variable {A B : ℕᵒᵖ ⥤ C}

/-- The actual derived-limit injection for an injective resolution tower. -/
def resolutionInjection (I : InjectiveResolution A) :
    left (resolutionTower I) 0 ⟶ (limit (resolutionTower I)).homology 1 :=
  injection (resolutionTower I) (resolutionDifference_epi I) 0 1 (by rfl)

/-- Positive resolution homology is zero, so the original Milnor right endpoint
vanishes and the actual derived injection is invertible. -/
instance resolutionInjection_isIso (I : InjectiveResolution A) :
    IsIso (resolutionInjection I) := by
  change IsIso ((leftIso (resolutionTower I) 0).hom ≫ (resolutionMilnor I).f)
  infer_instance

/-- The original H⁰ augmentation and actual derived-limit map realize R¹lim A
as degree-one homology of the same limit complex of coefficient resolutions. -/
def resolutionRealization (I : InjectiveResolution A) :
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj A ⟶
      (limit (resolutionTower I)).homology 1 :=
  ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map (resolutionHZeroTowerIso I).hom ≫
    resolutionInjection I

/-- The realization isomorphism is earned from the actual H⁰ and Milnor maps. -/
instance resolutionRealization_isIso (I : InjectiveResolution A) :
    IsIso (resolutionRealization I) := by
  dsimp only [resolutionRealization]
  infer_instance

def resolutionRealizationIso (I : InjectiveResolution A) :
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj A ≅
      (limit (resolutionTower I)).homology 1 := asIso (resolutionRealization I)

@[simp]
theorem resolutionRealizationIso_hom (I : InjectiveResolution A) :
    (resolutionRealizationIso I).hom = resolutionRealization I := rfl

/-- A compatible actual cochain lift gives the natural derived-limit/homology
realization square. -/
@[reassoc]
theorem resolutionRealization_naturality (a : A ⟶ B)
    (I : InjectiveResolution A) (J : InjectiveResolution B)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = a ≫ J.ι.f 0) :
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map a ≫ resolutionRealization J =
      resolutionRealization I ≫ homologyMap (limMap (resolutionTowerMap φ)) 1 := by
  rw [resolutionRealization, resolutionRealization, ← Category.assoc,
    ← Functor.map_comp, resolutionHZeroTowerIso_naturality a I J φ hφ,
    Functor.map_comp, Category.assoc]
  exact congrArg (fun f =>
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map (resolutionHZeroTowerIso I).hom ≫ f)
      (injection_naturality (resolutionDifference_epi I) (resolutionDifference_epi J)
        (resolutionTowerMap φ) 0 1 (by rfl))

/-- The inverse realization retains that same actual naturality square. -/
@[reassoc]
theorem resolutionRealizationIso_inv_naturality (a : A ⟶ B)
    (I : InjectiveResolution A) (J : InjectiveResolution B)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = a ≫ J.ι.f 0) :
    homologyMap (limMap (resolutionTowerMap φ)) 1 ≫ (resolutionRealizationIso J).inv =
      (resolutionRealizationIso I).inv ≫ ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map a := by
  apply (cancel_mono (resolutionRealizationIso J).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    resolutionRealizationIso_hom, resolutionRealization_naturality a I J φ hφ,
    Iso.inv_hom_id_assoc]

/-- The realization followed by the existing inverse Milnor injection is the
same actual derived map of the H⁰ augmentation, in concrete quotient coordinates. -/
@[reassoc]
theorem resolutionRealization_concrete_coordinates (I : InjectiveResolution A) :
    resolutionRealization I ≫ inv (resolutionMilnor I).f =
      ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map (resolutionHZeroTowerIso I).hom ≫
        (sequentialLimOneIsoRightDerived
          (sequentialHomologyTower (resolutionTower I) 0)).hom := by
  change (_ ≫ _ ≫ (resolutionMilnor I).f) ≫ inv (resolutionMilnor I).f = _
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end Resolution

end HomologicalComplex.SequentialDerivedMilnor
