/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainSequentialMilnorComparisons
public import MathlibExt.Algebra.Homology.CochainSequentialMilnorMaps

/-!
# Canonical Milnor maps for epic cochain Roos differences

For a sequential tower of cochain complexes, epimorphy of its cochain
Roos difference makes the existing limit/product/difference complex
short exact. Its native connecting morphism induces the canonical
`lim¹` map. The right Milnor map is `limit.post` for homology.

These maps form a short exact homology sequence and are natural for
arbitrary tower morphisms. Their construction requires no chosen
sections of the individual transitions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace CategoryTheory.Limits.CochainRoosEpiMilnor

open CochainSequentialMilnorHomology

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasCountableProducts (CochainComplex C ℤ) :=
  CochainComplex.countableProducts_cochainComplex

variable (F : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local instance : HasLimit F := hasLimit_of_sequential_product_and_kernel F
local instance (n : ℤ) : HasLimit (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  hasLimit_of_sequential_product_and_kernel _

/-- The canonical homology comparison is the native limit comparison. -/
def rightMap (n : ℤ) : (limit F).homology n ⟶
    limit (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  limit.post F (HomologicalComplex.homologyFunctor C (.up ℤ) n)

@[reassoc]
theorem rightMap_projection (n : ℤ) (k : ℕ) :
    rightMap F n ≫ limit.π (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) (op k) =
      HomologicalComplex.homologyMap (limit.π F (op k)) n :=
  limit.post_π F (HomologicalComplex.homologyFunctor C (.up ℤ) n) (op k)

@[reassoc]
theorem rightMap_toProduct (n : ℤ) :
    rightMap F n ≫ sequentialLimitToProduct (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) =
      HomologicalComplex.homologyMap (sequentialLimitToProduct F) n ≫
        (productHomologyIso F n).hom := by
  apply Pi.hom_ext
  intro k
  rw [Category.assoc, sequentialLimitToProduct_π, rightMap_projection,
    Category.assoc, productHomologyIso_projection,
    ← HomologicalComplex.homologyMap_comp, sequentialLimitToProduct_π]

private theorem limitInclusion_difference_homology (n : ℤ) :
    HomologicalComplex.homologyMap (sequentialLimitToProduct F) n ≫
      HomologicalComplex.homologyMap (sequentialDifference F) n = 0 := by
  rw [← HomologicalComplex.homologyMap_comp, sequentialLimitToProduct_comp_difference,
    HomologicalComplex.homologyMap_zero]

private theorem rightMap_eq_kernelLift (n : ℤ) :
    rightMap F n =
      kernel.lift (HomologicalComplex.homologyMap (sequentialDifference F) n)
        (HomologicalComplex.homologyMap (sequentialLimitToProduct F) n)
        (limitInclusion_difference_homology F n) ≫ (differenceKernelLimitIso F n).hom := by
  apply (cancel_mono
    (sequentialLimitToProduct (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n))).1
  rw [rightMap_toProduct, Category.assoc, differenceKernelLimitIso_toProduct,
    ← Category.assoc, kernel.lift_ι]

variable [Epi (sequentialDifference F)]

/-- Short exactness of the existing Roos complex follows from its actual epimorphism. -/
def roosShortExact : (sequentialLimitShortComplex F).ShortExact where
  exact := sequentialLimitShortComplex_exact F
  mono_f := inferInstance
  epi_g := inferInstance

/-- The native connecting map descends through the existing previous-difference cokernel. -/
def leftMap (n : ℤ) : sequentialLimOne
    (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1)) ⟶ (limit F).homology n :=
  (differenceCokernelIso F (n - 1)).inv ≫
    cokernel.desc (HomologicalComplex.homologyMap (sequentialDifference F) (n - 1))
      ((roosShortExact F).δ (n - 1) n (by change n - 1 + 1 = n; omega))
      ((roosShortExact F).comp_δ (n - 1) n (by change n - 1 + 1 = n; omega))

@[reassoc]
theorem leftMap_connecting (n : ℤ) :
    sequentialLimOneπ (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1)) ≫
        leftMap F n =
      (productHomologyIso F (n - 1)).inv ≫
        (roosShortExact F).δ (n - 1) n (by change n - 1 + 1 = n; omega) := by
  dsimp only [leftMap]
  rw [← Category.assoc, differenceCokernelIso_inverse_projection,
    Category.assoc, cokernel.π_desc]

private theorem leftMap_rightMap (n : ℤ) : leftMap F n ≫ rightMap F n = 0 := by
  apply (cancel_epi
    (sequentialLimOneπ (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1)))).1
  apply (cancel_mono
    (sequentialLimitToProduct (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n))).1
  simp only [Category.assoc, comp_zero, zero_comp]
  rw [leftMap_connecting_assoc, rightMap_toProduct]
  rw [← Category.assoc
      ((roosShortExact F).δ (n - 1) n (by change n - 1 + 1 = n; omega))
      (HomologicalComplex.homologyMap (sequentialLimitToProduct F) n)
      (productHomologyIso F n).hom,
    (roosShortExact F).δ_comp (n - 1) n (by change n - 1 + 1 = n; omega),
    zero_comp, comp_zero]

/-- The canonical Milnor homology sequence on the actual Roos-epimorphism domain. -/
def sequence (n : ℤ) : ShortComplex C :=
  ShortComplex.mk (leftMap F n) (rightMap F n) (by exact leftMap_rightMap F n)

theorem sequence_shortExact (n : ℤ) : (sequence F n).ShortExact := by
  let h := roosShortExact F
  have hr : (ComplexShape.up ℤ).Rel (n - 1) n := by change n - 1 + 1 = n; omega
  let δ := h.δ (n - 1) n hr
  let b₀ := HomologicalComplex.homologyMap (sequentialDifference F) (n - 1)
  let g := HomologicalComplex.homologyMap (sequentialLimitToProduct F) n
  let b₁ := HomologicalComplex.homologyMap (sequentialDifference F) n
  have w₀ : b₀ ≫ δ = 0 := h.comp_δ (n - 1) n hr
  have w₁ : δ ≫ g = 0 := h.δ_comp (n - 1) n hr
  let f := cokernel.desc b₀ δ w₀
  have wfg : f ≫ g = 0 := by
    apply (cancel_epi (cokernel.π b₀)).1
    simpa only [f, Category.assoc, cokernel.π_desc_assoc, comp_zero] using w₁
  let A := ShortComplex.mk f g wfg
  let B := ShortComplex.mk δ g w₁
  let φ : B ⟶ A :=
    { τ₁ := cokernel.π b₀
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp only [B, A, f, Category.comp_id, cokernel.π_desc]
      comm₂₃ := by simp only [B, A, Category.id_comp, Category.comp_id] }
  have hA : A.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
    (h.homology_exact₁ (n - 1) n hr)
  let T := sequence F n
  let ψ : T ⟶ A :=
    { τ₁ := (differenceCokernelIso F (n - 1)).inv
      τ₂ := 𝟙 _
      τ₃ := sequentialLimitToProduct (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) ≫
        (productHomologyIso F n).inv
      comm₁₂ := by
        have hf : (differenceCokernelIso F (n - 1)).inv ≫ f = leftMap F n := rfl
        simpa only [T, sequence, A, Category.comp_id] using hf
      comm₂₃ := by
        change (𝟙 _) ≫ g = rightMap F n ≫
          (sequentialLimitToProduct (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) ≫
            (productHomologyIso F n).inv)
        rw [Category.id_comp, ← Category.assoc, rightMap_toProduct,
          Category.assoc, Iso.hom_inv_id, Category.comp_id] }
  refine
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2 hA
      mono_f := ?_
      epi_g := ?_ }
  · letI : Mono f := (h.homology_exact₃ (n - 1) n hr).mono_cokernelDesc
    change Mono ((differenceCokernelIso F (n - 1)).inv ≫ f)
    infer_instance
  · let p := kernel.lift b₁ g (limitInclusion_difference_homology F n)
    letI : Epi p := (h.homology_exact₂ n).epi_kernelLift
    change Epi (rightMap F n)
    rw [rightMap_eq_kernelLift]
    infer_instance

variable (G : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local instance : HasLimit G := hasLimit_of_sequential_product_and_kernel G
local instance (n : ℤ) : HasLimit (G ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  hasLimit_of_sequential_product_and_kernel _

variable [Epi (sequentialDifference G)] (η : F ⟶ G)

private theorem productInverse_naturality (n : ℤ) :
    (productHomologyIso F n).inv ≫ HomologicalComplex.homologyMap (sequentialProductMap η) n =
      sequentialProductMap (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) n)) ≫
        (productHomologyIso G n).inv := by
  have h : HomologicalComplex.homologyMap (sequentialProductMap η) n ≫
      (productHomologyIso G n).hom = (productHomologyIso F n).hom ≫
        sequentialProductMap (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) n)) := by
    apply Pi.hom_ext
    intro k
    calc
      (HomologicalComplex.homologyMap (sequentialProductMap η) n ≫
          (productHomologyIso G n).hom) ≫
            Pi.π (fun k : ℕ => (G ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n).obj (op k)) k =
        HomologicalComplex.homologyMap
          (sequentialProductMap η ≫ Pi.π (fun k : ℕ => G.obj (op k)) k) n := by
            rw [Category.assoc, productHomologyIso_projection,
              HomologicalComplex.homologyMap_comp]
      _ = HomologicalComplex.homologyMap (Pi.π (fun k : ℕ => F.obj (op k)) k) n ≫
          HomologicalComplex.homologyMap (η.app (op k)) n := by
            rw [sequentialProductMap_π, HomologicalComplex.homologyMap_comp]
      _ = ((productHomologyIso F n).hom ≫ sequentialProductMap
          (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) n))) ≫
            Pi.π (fun k : ℕ => (G ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n).obj (op k)) k := by
            simp only [Category.assoc, sequentialProductMap_π,
              productHomologyIso_projection, productHomologyIso_projection_assoc,
              whiskerRight_app, HomologicalComplex.homologyFunctor_map]
  apply (cancel_mono (productHomologyIso G n).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The canonical `lim¹` map is natural on the actual Roos-epimorphism domain. -/
@[reassoc]
theorem leftMap_naturality (n : ℤ) :
    leftMap F n ≫ HomologicalComplex.homologyMap (limMap η) n =
      sequentialLimOneMap
        (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1))) ≫ leftMap G n := by
  have hr : (ComplexShape.up ℤ).Rel (n - 1) n := by change n - 1 + 1 = n; omega
  have hδ : (roosShortExact F).δ (n - 1) n hr ≫
      HomologicalComplex.homologyMap (limMap η) n =
    HomologicalComplex.homologyMap (sequentialProductMap η) (n - 1) ≫
      (roosShortExact G).δ (n - 1) n hr :=
    HomologicalComplex.HomologySequence.δ_naturality
      (CochainSequentialMilnorNaturality.limitShortComplexMap F G η)
      (roosShortExact F) (roosShortExact G) (n - 1) n hr
  apply (cancel_epi
    (sequentialLimOneπ (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1)))).1
  calc
    _ = (productHomologyIso F (n - 1)).inv ≫
        ((roosShortExact F).δ (n - 1) n hr ≫ HomologicalComplex.homologyMap (limMap η) n) := by
      rw [← Category.assoc, leftMap_connecting, Category.assoc]
    _ = (productHomologyIso F (n - 1)).inv ≫
        (HomologicalComplex.homologyMap (sequentialProductMap η) (n - 1) ≫
          (roosShortExact G).δ (n - 1) n hr) := by rw [hδ]
    _ = sequentialProductMap
        (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1))) ≫
          ((productHomologyIso G (n - 1)).inv ≫ (roosShortExact G).δ (n - 1) n hr) := by
      rw [← Category.assoc, productInverse_naturality, Category.assoc]
    _ = sequentialLimOneπ (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1)) ≫
        (sequentialLimOneMap
          (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1))) ≫ leftMap G n) := by
      rw [← leftMap_connecting G n, ← Category.assoc,
        ← sequentialLimOneπ_comp_map, Category.assoc]

/-- The native limit comparison is natural for every tower morphism. -/
@[reassoc]
theorem rightMap_naturality (n : ℤ) :
    HomologicalComplex.homologyMap (limMap η) n ≫ rightMap G n =
      rightMap F n ≫ limMap (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) n)) := by
  apply limit.hom_ext
  rintro ⟨k⟩
  rw [Category.assoc, rightMap_projection, Category.assoc,
    limMap_π, ← Category.assoc, rightMap_projection]
  change HomologicalComplex.homologyMap (limMap η) n ≫
      HomologicalComplex.homologyMap (limit.π G (op k)) n =
    HomologicalComplex.homologyMap (limit.π F (op k)) n ≫
      HomologicalComplex.homologyMap (η.app (op k)) n
  rw [← HomologicalComplex.homologyMap_comp, limMap_π, HomologicalComplex.homologyMap_comp]

/-- A tower morphism induces the canonical Milnor homology morphism. -/
def sequenceMap (n : ℤ) : sequence F n ⟶ sequence G n where
  τ₁ := sequentialLimOneMap
    (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1)))
  τ₂ := HomologicalComplex.homologyMap (limMap η) n
  τ₃ := limMap (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) n))
  comm₁₂ := (leftMap_naturality F G η n).symm
  comm₂₃ := rightMap_naturality F G η n

@[reassoc]
theorem sequenceMap_left_quotient (n : ℤ) :
    sequentialLimOneπ (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1)) ≫
        (sequenceMap F G η n).τ₁ =
      sequentialProductMap
        (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1))) ≫
          sequentialLimOneπ (G ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1)) :=
  sequentialLimOneπ_comp_map _

@[reassoc]
theorem sequenceMap_right_projection (n : ℤ) (k : ℕ) :
    (sequenceMap F G η n).τ₃ ≫
        limit.π (G ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) (op k) =
      limit.π (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) (op k) ≫
        HomologicalComplex.homologyMap (η.app (op k)) n := by
  change limMap (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) n)) ≫
    limit.π (G ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) (op k) = _
  exact limMap_π _ _

end CategoryTheory.Limits.CochainRoosEpiMilnor
