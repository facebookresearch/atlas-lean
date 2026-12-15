/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.RingTheory.DifferentialGraded.CoradicalStageMonotonicity
public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Coradical stage diagram

The covariant `ℕ`-indexed diagram of coradical stage kernels and the natural
transformation induced by `stageKernelMap`.

For a candidate `Δbar : C ⟶ C ⊗ C`, `IsInFilt.stageMonoSucc`
gives successor inclusions `Fₙ → Fₙ₊₁`. `IsInFilt.stageFiltration` packages
the stage kernels and general inclusions `IsInFilt.stageMono` as a canonical
`CategoryTheory.Filtration C ℕ`; `IsInFilt.stageDiagram` is its underlying
diagram. Thin identity and composition laws for the general inclusion
`IsInFilt.stageMono` hold by `Functor.OfSequence.map_id/map_comp`, with the
successor identification by `map_le_succ`, mirroring `stageKernelMap_id/comp`.
Over a coaugmentation-preserving comonoid map, `stageKernelMap` assembles via
`CategoryTheory.FilteredObject.homMk` into a filtered-object map between the
stage filtered objects; `stageDiagramMap` is its `.natTrans` projection.

## Maps and computation laws

* `IsInFilt.stageMono_id`: thin identity law for the general stage inclusion.
* `IsInFilt.stageMono_comp`: thin composition law for the general inclusion.
* `IsInFilt.stageFiltration`: canonical `Filtration` from the stage kernels
  and `IsInFilt.stageMono` via the `MonoOver` API.
* `IsInFilt.stageFiltration_diagram_map`: underlying maps agree with
  `IsInFilt.stageMono`.
* `IsInFilt.stageDiagram`: covariant `ℕ`-diagram, defined as
  `(stageFiltration Δbar).diagram`.
* `IsInFilt.stageDiagram_obj`: object computation (`rfl`).
* `IsInFilt.stageDiagram_map_succ`: successor-map computation via
  `stageFiltration_diagram_map` and `Functor.OfSequence.map_le_succ`.
* `IsInFilt.stageFilteredObject`: filtered object pairing `C` with its
  stage filtration.
* `stageFilteredObjectMap`: filtered-object map via `FilteredObject.homMk`
  from `stageKernelMap` and `stageKernelMap_ι`.
* `stageDiagramMap`: natural transformation between stage diagrams, defined
  as the `.natTrans` projection of `stageFilteredObjectMap`.
* `stageDiagramMap_id`: identity law at the natural-transformation level from
  pointwise `stageKernelMap_id` via `NatTrans.ext`.
* `stageDiagramMap_comp`: composition law at the natural-transformation level from
  pointwise `stageKernelMap_comp` via `NatTrans.ext`, preserving the covariant
  witness `ηC ≫ (u ≫ v)` via `← Category.assoc`.


-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C D : CochainComplex (ModuleCat R) ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable [ComonObj C] [ComonObj D]

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- Thin identity law for the general stage inclusion, by
`Functor.OfSequence.map_id`. -/
theorem IsInFilt.stageMono_id
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n : ℕ) (h : n ≤ n) :
    IsInFilt.stageMono Δbar n n h = 𝟙 _ := by
  -- Thin compatibility: cancel against the filtration inclusion
  -- (`Filtration.ι` is `stageSubcomplexι`; cf. `Filtration.ι.naturality`).
  apply (cancel_mono (kernel.ι (redComulPowFrom Δbar (n + 1)))).1
  change IsInFilt.stageMono Δbar n n h ≫ IsInFilt.stageSubcomplexι Δbar n =
    𝟙 _ ≫ IsInFilt.stageSubcomplexι Δbar n
  rw [IsInFilt.stageMono_ι, Category.id_comp]

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- Thin composition law for the general stage inclusion, by
`Functor.OfSequence.map_comp`. -/
theorem IsInFilt.stageMono_comp
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n m k : ℕ) (h1 : n ≤ m) (h2 : m ≤ k) :
    IsInFilt.stageMono Δbar n m h1 ≫
        IsInFilt.stageMono Δbar m k h2 =
      IsInFilt.stageMono Δbar n k (le_trans h1 h2) := by
  -- Thin compatibility: cancel against the filtration inclusion.
  apply (cancel_mono (kernel.ι (redComulPowFrom Δbar (k + 1)))).1
  change (IsInFilt.stageMono Δbar n m h1 ≫ IsInFilt.stageMono Δbar m k h2) ≫
      IsInFilt.stageSubcomplexι Δbar k =
    IsInFilt.stageMono Δbar n k (le_trans h1 h2) ≫
      IsInFilt.stageSubcomplexι Δbar k
  rw [Category.assoc, IsInFilt.stageMono_ι, IsInFilt.stageMono_ι,
    IsInFilt.stageMono_ι]

/-- Canonical filtration from the stage kernels and general inclusions,
via the `MonoOver` API. -/
noncomputable def IsInFilt.stageFiltration
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) :
    CategoryTheory.Filtration C ℕ where
  toMonoOver :=
    { obj := fun n =>
        let inc := IsInFilt.stageSubcomplexι Δbar n;
        MonoOver.mk inc (hf := by
          change Mono (kernel.ι (redComulPowFrom Δbar (n + 1)))
          dsimp [IsInFilt.stageSubcomplexι, kernel.ι]
          exact CategoryTheory.Limits.equalizer.ι_mono)
      map := fun {i j} φ =>
        MonoOver.homMk (IsInFilt.stageMono Δbar i j (leOfHom φ))
          (IsInFilt.stageMono_ι Δbar i j (leOfHom φ))
      map_id := by
        intros
        apply Subsingleton.elim
      map_comp := by
        intros
        apply Subsingleton.elim }

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- Underlying maps of the stage filtration agree with `IsInFilt.stageMono`. -/
theorem IsInFilt.stageFiltration_diagram_map
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n m : ℕ) (h : n ≤ m) :
    (IsInFilt.stageFiltration Δbar).diagram.map (homOfLE h) =
      IsInFilt.stageMono Δbar n m h :=
  rfl

/-- Covariant `ℕ`-indexed stage diagram as the underlying diagram of the
stage filtration. -/
noncomputable def IsInFilt.stageDiagram
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) :
    ℕ ⥤ CochainComplex (ModuleCat R) ℤ :=
  (IsInFilt.stageFiltration Δbar).diagram

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- Object computation for the stage diagram. -/
@[simp]
theorem IsInFilt.stageDiagram_obj
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n : ℕ) :
    (IsInFilt.stageDiagram Δbar).obj n =
      IsInFilt.stageSubcomplex Δbar n :=
  rfl

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- Successor-map computation for the stage diagram. -/
@[simp]
theorem IsInFilt.stageDiagram_map_succ
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n : ℕ) :
    (IsInFilt.stageDiagram Δbar).map
        (homOfLE (Nat.le_add_right n 1)) =
      IsInFilt.stageMonoSucc Δbar n := by
  unfold IsInFilt.stageDiagram
  rw [IsInFilt.stageFiltration_diagram_map]
  -- Thin compatibility: both sides restrict to the filtration inclusion.
  apply (cancel_mono (kernel.ι (redComulPowFrom Δbar (n + 1 + 1)))).1
  change IsInFilt.stageMono Δbar n (n + 1) (Nat.le_add_right n 1) ≫
      IsInFilt.stageSubcomplexι Δbar (n + 1) =
    IsInFilt.stageMonoSucc Δbar n ≫ IsInFilt.stageSubcomplexι Δbar (n + 1)
  rw [IsInFilt.stageMono_ι, IsInFilt.stageMonoSucc_ι]

/-- Filtered object pairing `C` with its stage filtration. -/
noncomputable def IsInFilt.stageFilteredObject
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) :
    CategoryTheory.FilteredObject (CochainComplex (ModuleCat R) ℤ) ℕ where
  X := C
  filtration := IsInFilt.stageFiltration Δbar

/-- Filtered-object map between stage filtered objects via
`FilteredObject.homMk` from `stageKernelMap` and `stageKernelMap_ι`. -/
noncomputable def stageFilteredObjectMap
    {ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C}
    {ηD : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ D}
    {ΔbarC : C ⟶ HomologicalComplex.tensorObj C C}
    {ΔbarD : D ⟶ HomologicalComplex.tensorObj D D}
    (hRedC : IsRedComul ηC ΔbarC) (hRedD : IsRedComul ηD ΔbarD)
    (u : C ⟶ D) [IsComonHom u]
    (hη : ηC ≫ u = ηD) :
    IsInFilt.stageFilteredObject ΔbarC ⟶
      IsInFilt.stageFilteredObject ΔbarD :=
  CategoryTheory.FilteredObject.homMk u
    (fun n => stageKernelMap hRedC hRedD u hη n)
    (fun n => stageKernelMap_ι hRedC hRedD u hη n)

/-- Natural transformation between stage diagrams as the `.natTrans`
projection of `stageFilteredObjectMap`. -/
noncomputable def stageDiagramMap
    {ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C}
    {ηD : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ D}
    {ΔbarC : C ⟶ HomologicalComplex.tensorObj C C}
    {ΔbarD : D ⟶ HomologicalComplex.tensorObj D D}
    (hRedC : IsRedComul ηC ΔbarC) (hRedD : IsRedComul ηD ΔbarD)
    (u : C ⟶ D) [IsComonHom u]
    (hη : ηC ≫ u = ηD) :
    IsInFilt.stageDiagram ΔbarC ⟶
      IsInFilt.stageDiagram ΔbarD :=
  (stageFilteredObjectMap hRedC hRedD u hη).natTrans

/-- Identity law for the stage-diagram map at the natural-transformation level,
from pointwise `stageKernelMap_id` via `NatTrans.ext`. -/
theorem stageDiagramMap_id
    {η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C}
    {Δbar : C ⟶ HomologicalComplex.tensorObj C C}
    (hRed : IsRedComul η Δbar) :
    stageDiagramMap hRed hRed (𝟙 C) (Category.comp_id η) =
      𝟙 _ := by
  apply NatTrans.ext
  funext n
  change stageKernelMap hRed hRed (𝟙 C) (Category.comp_id η) n = 𝟙 _
  exact stageKernelMap_id η Δbar hRed n

/-- Composition law for the stage-diagram map at the natural-transformation level,
from pointwise `stageKernelMap_comp` via `NatTrans.ext`, preserving the covariant
witness `ηC ≫ (u ≫ v)` via `← Category.assoc`. -/
theorem stageDiagramMap_comp
    {E : CochainComplex (ModuleCat R) ℤ} [ComonObj E]
    {ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C}
    {ηD : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ D}
    {ηE : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ E}
    {ΔbarC : C ⟶ HomologicalComplex.tensorObj C C}
    {ΔbarD : D ⟶ HomologicalComplex.tensorObj D D}
    {ΔbarE : E ⟶ HomologicalComplex.tensorObj E E}
    (hRedC : IsRedComul ηC ΔbarC) (hRedD : IsRedComul ηD ΔbarD)
    (hRedE : IsRedComul ηE ΔbarE)
    (u : C ⟶ D) (v : D ⟶ E) [IsComonHom u] [IsComonHom v]
    (huv1 : ηC ≫ u = ηD) (huv2 : ηD ≫ v = ηE) :
    stageDiagramMap hRedC hRedD u huv1 ≫
        stageDiagramMap hRedD hRedE v huv2 =
      stageDiagramMap hRedC hRedE (u ≫ v)
        (by rw [← Category.assoc, huv1, huv2]) := by
  apply NatTrans.ext
  funext n
  change stageKernelMap hRedC hRedD u huv1 n ≫
      stageKernelMap hRedD hRedE v huv2 n =
    stageKernelMap hRedC hRedE (u ≫ v) (by rw [← Category.assoc, huv1, huv2]) n
  exact stageKernelMap_comp ηC ηD ηE ΔbarC ΔbarD ΔbarE hRedC hRedD hRedE u v
    huv1 huv2 n

end CochainComplex
