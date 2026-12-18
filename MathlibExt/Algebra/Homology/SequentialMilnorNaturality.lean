/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SequentialMilnor
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence

/-!
# Naturality of the original Milnor short exact sequences

An actual tower transformation maps the original complex Roos sequence.
Native connecting-map naturality and the canonical product-homology charts
give the Milnor sequence map with the original lim-one, homology-limit and
stage-homology limit components. Chosen graded sections need not commute
with the transformation. The resulting maps form diagrams for arbitrary
indexing categories.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uJ vJ

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

attribute [local instance] complexCountableProductsForRoos

/-- Native Roos kernel cones give the ordinary limits of inverse towers. -/
def milnorTowerLimits : HasLimitsOfShape ℕᵒᵖ C where
  has_limit A := HasLimit.mk ⟨sequentialKernelCone A, sequentialKernelConeIsLimit A⟩

attribute [local instance] milnorTowerLimits

/-- Native complex Roos kernel cones give the ordinary limits of complex towers. -/
def milnorComplexTowerLimits : HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ) where
  has_limit A := HasLimit.mk ⟨sequentialKernelCone A, sequentialKernelConeIsLimit A⟩

attribute [local instance] milnorComplexTowerLimits

local notation "H" n => homologyFunctor C (.up ℤ) n

/-- The actual tower maps induce the original complex Roos sequence map. -/
def sequentialComplexRoosMap {T U : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : T ⟶ U) :
    sequentialLimitShortComplex T ⟶ sequentialLimitShortComplex U where
  τ₁ := limMap α
  τ₂ := sequentialProductMap α
  τ₃ := sequentialProductMap α
  comm₁₂ := (sequentialLimitToProduct_naturality α).symm
  comm₂₃ := sequentialDifference_naturality α

/-- Native connecting maps commute with the original limit and product maps. -/
@[reassoc]
theorem sequentialComplexRoosMap_δ_naturality
    {T U : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : T ⟶ U)
    (s : ∀ (m : ℕ) (i : ℤ), (T.obj (Opposite.op m)).X i ⟶
      (T.obj (Opposite.op (m + 1))).X i)
    (hs : ∀ (m : ℕ) (i : ℤ), s m i ≫
      (T.map (homOfLE (Nat.le_succ m)).op).f i = 𝟙 _)
    (t : ∀ (m : ℕ) (i : ℤ), (U.obj (Opposite.op m)).X i ⟶
      (U.obj (Opposite.op (m + 1))).X i)
    (ht : ∀ (m : ℕ) (i : ℤ), t m i ≫
      (U.map (homOfLE (Nat.le_succ m)).op).f i = 𝟙 _)
    (k n : ℤ) (hkn : (ComplexShape.up ℤ).Rel k n) :
    (sequentialComplexRoosShortExact T s hs).δ k n hkn ≫ homologyMap (limMap α) n =
      homologyMap (sequentialProductMap α) k ≫
        (sequentialComplexRoosShortExact U t ht).δ k n hkn :=
  HomologySequence.δ_naturality (sequentialComplexRoosMap α)
    (sequentialComplexRoosShortExact T s hs) (sequentialComplexRoosShortExact U t ht)
    k n hkn

section ExactProducts

variable [HasExactLimitsOfShape (Discrete ℕ) C]

/-- The inverse canonical product charts commute with actual tower maps. -/
@[reassoc]
theorem sequentialProductHomologyIso_inv_naturality
    {T U : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : T ⟶ U) (i : ℤ) :
    sequentialProductMap (Functor.whiskerRight α (H i)) ≫
        (sequentialProductHomologyIso U i).inv =
      (sequentialProductHomologyIso T i).inv ≫ homologyMap (sequentialProductMap α) i := by
  apply (cancel_mono (sequentialProductHomologyIso U i).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    sequentialProductHomologyIso_naturality, Iso.inv_hom_id_assoc]

variable {T U : ℕᵒᵖ ⥤ CochainComplex C ℤ}
  (n : ℤ)
  (s : ∀ (m : ℕ) (i : ℤ), (T.obj (Opposite.op m)).X i ⟶
    (T.obj (Opposite.op (m + 1))).X i)
  (hs : ∀ (m : ℕ) (i : ℤ), s m i ≫
    (T.map (homOfLE (Nat.le_succ m)).op).f i = 𝟙 _)
  (t : ∀ (m : ℕ) (i : ℤ), (U.obj (Opposite.op m)).X i ⟶
    (U.obj (Opposite.op (m + 1))).X i)
  (ht : ∀ (m : ℕ) (i : ℤ), t m i ≫
    (U.map (homOfLE (Nat.le_succ m)).op).f i = 𝟙 _)

/-- The Milnor map has the concrete original lim-one, homology-limit and
stage-homology limit components. -/
def sequentialMilnorShortComplexMap (α : T ⟶ U) :
    sequentialMilnorShortComplex T s hs n ⟶ sequentialMilnorShortComplex U t ht n where
  τ₁ := sequentialLimOneMap (Functor.whiskerRight α (H (n - 1)))
  τ₂ := homologyMap (limMap α) n
  τ₃ := limMap (Functor.whiskerRight α (H n))
  comm₁₂ := by
    apply (cancel_epi (sequentialLimOneπ (T ⋙ H (n - 1)))).1
    simp only [Category.assoc, sequentialLimOneπ_comp_map_assoc,
      sequentialMilnorShortComplex_π_f, sequentialMilnorShortComplex_π_f_assoc,
      sequentialProductHomologyIso_inv_naturality_assoc]
    rw [← sequentialComplexRoosMap_δ_naturality α s hs t ht (n - 1) n
      (by change n - 1 + 1 = n; omega)]
  comm₂₃ := by
    apply limit.hom_ext
    rintro ⟨m⟩
    simp only [Category.assoc, sequentialMilnorShortComplex_g_π,
      sequentialMilnorShortComplex_g_π_assoc, limMap_π]
    rw [← homologyMap_comp, limMap_π, homologyMap_comp]

/-- The first component retains the original concrete lim-one map. -/
@[simp]
theorem sequentialMilnorShortComplexMap_τ₁ (α : T ⟶ U) :
    (sequentialMilnorShortComplexMap n s hs t ht α).τ₁ =
      sequentialLimOneMap (Functor.whiskerRight α (H (n - 1))) := rfl

/-- The middle component is homology of the original inverse-limit map. -/
@[simp]
theorem sequentialMilnorShortComplexMap_τ₂ (α : T ⟶ U) :
    (sequentialMilnorShortComplexMap n s hs t ht α).τ₂ = homologyMap (limMap α) n := rfl

/-- The last component retains the native limit map of stage homology. -/
@[simp]
theorem sequentialMilnorShortComplexMap_τ₃ (α : T ⟶ U) :
    (sequentialMilnorShortComplexMap n s hs t ht α).τ₃ =
      limMap (Functor.whiskerRight α (H n)) := rfl

/-- The original Milnor map preserves identity transformations. -/
@[simp]
theorem sequentialMilnorShortComplexMap_id :
    sequentialMilnorShortComplexMap n s hs s hs (𝟙 T) =
      𝟙 (sequentialMilnorShortComplex T s hs n) := by
  apply ShortComplex.Hom.ext
  · change sequentialLimOneMap (Functor.whiskerRight (𝟙 T) (H (n - 1))) = 𝟙 _
    rw [Functor.whiskerRight_id', sequentialLimOneMap_id]
  · change homologyMap (limMap (𝟙 T)) n = 𝟙 _
    have h : limMap (𝟙 T) = 𝟙 (limit T) :=
      (lim (J := ℕᵒᵖ) (C := CochainComplex C ℤ)).map_id T
    rw [h, homologyMap_id]
  · change limMap (Functor.whiskerRight (𝟙 T) (H n)) = 𝟙 _
    rw [Functor.whiskerRight_id']
    exact (lim (J := ℕᵒᵖ) (C := C)).map_id (T ⋙ H n)

/-- The original lim-one and limit maps give composition of Milnor maps. -/
theorem sequentialMilnorShortComplexMap_comp
    {V : ℕᵒᵖ ⥤ CochainComplex C ℤ}
    (v : ∀ (m : ℕ) (i : ℤ), (V.obj (Opposite.op m)).X i ⟶
      (V.obj (Opposite.op (m + 1))).X i)
    (hv : ∀ (m : ℕ) (i : ℤ), v m i ≫
      (V.map (homOfLE (Nat.le_succ m)).op).f i = 𝟙 _)
    (α : T ⟶ U) (β : U ⟶ V) :
    sequentialMilnorShortComplexMap n s hs v hv (α ≫ β) =
      sequentialMilnorShortComplexMap n s hs t ht α ≫
        sequentialMilnorShortComplexMap n t ht v hv β := by
  apply ShortComplex.Hom.ext
  · change sequentialLimOneMap (Functor.whiskerRight (α ≫ β) (H (n - 1))) = _
    rw [Functor.whiskerRight_comp, sequentialLimOneMap_comp]
  · change homologyMap (limMap (α ≫ β)) n =
      homologyMap (limMap α) n ≫ homologyMap (limMap β) n
    have h : limMap (α ≫ β) = limMap α ≫ limMap β :=
      (lim (J := ℕᵒᵖ) (C := CochainComplex C ℤ)).map_comp α β
    rw [h, homologyMap_comp]
  · change limMap (Functor.whiskerRight (α ≫ β) (H n)) = _
    rw [Functor.whiskerRight_comp]
    exact (lim (J := ℕᵒᵖ) (C := C)).map_comp _ _

end ExactProducts

section Families

variable [HasExactLimitsOfShape (Discrete ℕ) C]
  {J : Type uJ} [Category.{vJ} J]
  (A : J ⥤ (ℕᵒᵖ ⥤ CochainComplex C ℤ))
  (s : ∀ (j : J) (m : ℕ) (i : ℤ), ((A.obj j).obj (Opposite.op m)).X i ⟶
    ((A.obj j).obj (Opposite.op (m + 1))).X i)
  (hs : ∀ (j : J) (m : ℕ) (i : ℤ), s j m i ≫
    ((A.obj j).map (homOfLE (Nat.le_succ m)).op).f i = 𝟙 _)
  (n : ℤ)

/-- Arbitrary original tower families give a functor of actual Milnor sequences. -/
def sequentialMilnorFamily : J ⥤ ShortComplex C where
  obj j := sequentialMilnorShortComplex (A.obj j) (s j) (hs j) n
  map {j k} f := sequentialMilnorShortComplexMap n (s j) (hs j) (s k) (hs k) (A.map f)
  map_id j := by
    rw [A.map_id, sequentialMilnorShortComplexMap_id]
  map_comp f g := by
    rw [A.map_comp, sequentialMilnorShortComplexMap_comp]

/-- Every family object retains the actual native Milnor short exact sequence. -/
theorem sequentialMilnorFamily_shortExact (j : J) :
    ((sequentialMilnorFamily A s hs n).obj j).ShortExact :=
  sequentialMilnorShortComplex_shortExact (A.obj j) (s j) (hs j) n

end Families

end HomologicalComplex
