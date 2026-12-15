/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RingTheory.DifferentialGraded.CoradicalStageMonotonicity

/-!
# Elementwise conilpotence from spanning images

In each degree the union of the native coradical stages is a submodule.
It contains the coaugmentation and the images of conilpotent sources.
If these images span each degree, every element has a finite coradical bound.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
attribute [local instance] ComonObj.instTensorUnit

namespace CochainComplex.CoradicalElementwiseImages

universe u v
variable {R : Type u} [CommRing R]
variable [∀ X Y : GradedObject ℤ (ModuleCat.{u} R), GradedObject.HasTensor X Y]
variable [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).obj X)]
variable [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).flip.obj X)]
variable [∀ W X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensorTensor₂₃ X Y Z]

variable {C D : CochainComplex (ModuleCat.{u} R) ℤ} [ComonObj C] [ComonObj D]

section KernelStages

omit [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R)) ((curriedTensor (ModuleCat.{u} R)).obj X)]
  [∀ W X Y Z : GradedObject ℤ (ModuleCat.{u} R), GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [ComonObj C]

/-- Original native coradical membership is a genuine component kernel submodule. -/
def originalCoradicalPiece (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (n : ℕ) (i : ℤ) :
    Submodule R (C.X i) := LinearMap.ker ((redComulPowFrom Δbar (n + 1)).f i).hom

/-- The original iterate factorization gives actual successor coradical monotonicity. -/
theorem originalIsInFilt_succ
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (n : ℕ) (i : ℤ) (x : C.X i)
    (hx : IsInFilt Δbar n i x) : IsInFilt Δbar (n + 1) i x := by
  change ((redComulPowFrom Δbar ((n + 1) + 1)).f i).hom x = 0
  change ((redComulPowFrom Δbar (n + 1)).f i).hom x = 0 at hx
  rw [stageStepFactor_spec Δbar (n + 1), HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero]

/-- Every actual later coradical stage contains the original element's earlier native bound. -/
theorem originalIsInFilt_mono
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (n m : ℕ) (hnm : n ≤ m)
    (i : ℤ) (x : C.X i) (hx : IsInFilt Δbar n i x) : IsInFilt Δbar m i x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => exact hx
  | succ k ih => exact originalIsInFilt_succ Δbar (n + k) i x ih

/-- The original literal component kernel stages are monotone submodules. -/
theorem originalCoradicalPiece_mono
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (i : ℤ) :
    Monotone (fun n => originalCoradicalPiece Δbar n i) := by
  intro n m hnm x hx
  exact originalIsInFilt_mono Δbar n m hnm i x hx

/-- The union of the original native coradical stages, as an actual degree submodule. -/
def originalCoradicalExhaustionPiece
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (i : ℤ) : Submodule R (C.X i) :=
  ⨆ n : ℕ, originalCoradicalPiece Δbar n i

/-- Membership in the directed native union is exactly an elementwise finite original IsInFilt
bound. -/
theorem originalCoradicalExhaustionPiece_mem_iff
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (i : ℤ) (x : C.X i) :
    x ∈ originalCoradicalExhaustionPiece Δbar i ↔ ∃ n, IsInFilt Δbar n i x := by
  change x ∈ ⨆ n, originalCoradicalPiece Δbar n i ↔ ∃ n, x ∈ originalCoradicalPiece Δbar n i
  exact Submodule.mem_iSup_of_directed (fun n => originalCoradicalPiece Δbar n i)
    (originalCoradicalPiece_mono Δbar i).directed_le

end KernelStages

/-- Honest original coaugmentation-preserving comonoid maps preserve every native coradical
bound. -/
theorem originalIsInFilt_map
    {ηC : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C}
    {ηD : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ D}
    {ΔbarC : C ⟶ HomologicalComplex.tensorObj C C}
    {ΔbarD : D ⟶ HomologicalComplex.tensorObj D D}
    (hRedC : IsRedComul ηC ΔbarC) (hRedD : IsRedComul ηD ΔbarD)
    (f : C ⟶ D) [IsComonHom f] (hη : ηC ≫ f = ηD)
    (n : ℕ) (i : ℤ) (x : C.X i) (hx : IsInFilt ΔbarC n i x) :
    IsInFilt ΔbarD n i ((f.f i).hom x) := by
  have h := congrArg (fun q => (q.f i).hom x)
    (redComulPowFrom_naturality hRedC hRedD f hη (n + 1))
  change ((redComulPowFrom ΔbarD (n + 1)).f i).hom ((f.f i).hom x) =
    ((tensorPowMap f ((n + 1) + 1)).f i).hom (((redComulPowFrom ΔbarC (n + 1)).f i).hom x) at h
  change ((redComulPowFrom ΔbarC (n + 1)).f i).hom x = 0 at hx
  change ((redComulPowFrom ΔbarD (n + 1)).f i).hom ((f.f i).hom x) = 0
  exact h.trans (by rw [hx, map_zero])

/-- Every actual image of an original elementwise conilpotent source is exhausted by the
target's native stages. -/
theorem originalCoradical_image_range_le
    {ηC : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C}
    {ηD : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ D}
    {ΔbarC : C ⟶ HomologicalComplex.tensorObj C C}
    {ΔbarD : D ⟶ HomologicalComplex.tensorObj D D}
    (hC : IsConilpotent ηC ΔbarC) (hD : IsRedComul ηD ΔbarD)
    (f : C ⟶ D) [IsComonHom f] (hη : ηC ≫ f = ηD) (i : ℤ) :
    LinearMap.range (f.f i).hom ≤ originalCoradicalExhaustionPiece ΔbarD i := by
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨n, hn⟩ := hC.2 i x
  exact (originalCoradicalExhaustionPiece_mem_iff ΔbarD i _).mpr
    ⟨n, originalIsInFilt_map hC.1 hD f hη n i x hn⟩

/-- The genuine original coaugmentation image lies in every native coradical stage. -/
theorem originalIsInFilt_coaug
    (η : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (hRed : IsRedComul η Δbar)
    (n : ℕ) (i : ℤ) (r : (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).X i) :
    IsInFilt Δbar n i ((η.f i).hom r) := by
  have hPow : η ≫ redComulPowFrom Δbar 1 = 0 := by
    erw [redComulPowFrom_succ Δbar 0, ← Category.assoc, hRed.2.2.1, zero_comp]
  have hPoint := congrArg (fun q => (q.f i).hom r) hPow
  have hZero : IsInFilt Δbar 0 i ((η.f i).hom r) := hPoint
  exact originalIsInFilt_mono Δbar 0 n (Nat.zero_le n) i _ hZero

/-- The original unit image is exhausted by the same actual coradical stages. -/
theorem originalCoradical_coaug_range_le
    (η : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (hRed : IsRedComul η Δbar) (i : ℤ) :
    LinearMap.range (η.f i).hom ≤ originalCoradicalExhaustionPiece Δbar i := by
  intro x hx
  obtain ⟨r, rfl⟩ := hx
  exact (originalCoradicalExhaustionPiece_mem_iff Δbar i _).mpr
    ⟨0, originalIsInFilt_coaug η Δbar hRed 0 i r⟩

/-- Genuine degree generation by the original unit and source images derives target elementwise
conilpotence. -/
theorem originalIsConilpotent_of_augmented_spanning_images
    {J : Type v} (S : J → CochainComplex (ModuleCat.{u} R) ℤ) [∀ j, ComonObj (S j)]
    (ηS : ∀ j, 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ S j)
    (ΔS : ∀ j, S j ⟶ HomologicalComplex.tensorObj (S j) (S j))
    (hS : ∀ j, IsConilpotent (ηS j) (ΔS j))
    (ηD : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ D)
    (ΔD : D ⟶ HomologicalComplex.tensorObj D D) (hD : IsRedComul ηD ΔD)
    (f : ∀ j, S j ⟶ D) [∀ j, IsComonHom (f j)] (hη : ∀ j, ηS j ≫ f j = ηD)
    (hCover : ∀ i : ℤ, LinearMap.range (ηD.f i).hom ⊔ (⨆ j, LinearMap.range ((f j).f i).hom) = ⊤) :
    IsConilpotent ηD ΔD := by
  refine ⟨hD, ?_⟩
  intro i x
  have hImages : LinearMap.range (ηD.f i).hom ⊔ (⨆ j, LinearMap.range ((f j).f i).hom) ≤
      originalCoradicalExhaustionPiece ΔD i :=
    sup_le (originalCoradical_coaug_range_le ηD ΔD hD i)
      (iSup_le fun j => originalCoradical_image_range_le (hS j) hD (f j) (hη j) i)
  have hx : x ∈ LinearMap.range (ηD.f i).hom ⊔ (⨆ j, LinearMap.range ((f j).f i).hom) := by
    rw [hCover i]
    exact Submodule.mem_top
  exact (originalCoradicalExhaustionPiece_mem_iff ΔD i x).mp (hImages hx)

end CochainComplex.CoradicalElementwiseImages
