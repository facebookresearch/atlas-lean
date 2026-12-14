/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageTower

/-!
# Maps of the initial-page cycle tower

A spectral-sequence morphism maps every recursive initial-page stage by the
universal property of its cycles pullback. The stage map preserves both the
inclusion into the initial page and the projection to the current page.
Isomorphisms therefore transport the actual finite cycle and boundary
subobjects of the initial page.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uκ

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type uκ} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E F G : SpectralSequence C c r₀}

/-- A map between the actual stages, preserving their two original maps. -/
structure InitialPageStageMap (φ : E ⟶ F) (i : κ) (k : ℕ) where
  hom : (initialPageStage E i k).obj ⟶ (initialPageStage F i k).obj
  incl : hom ≫ (initialPageStage F i k).incl =
    (initialPageStage E i k).incl ≫ (φ.hom (r₀ + (0 : ℕ)) (by omega)).f i
  proj : hom ≫ (initialPageStage F i k).proj =
    (initialPageStage E i k).proj ≫ (φ.hom (r₀ + k) (by omega)).f i

namespace InitialPageStageMap

attribute [reassoc] incl proj

/-- The next stage map is the pullback map of the existing stage and cycle maps. -/
def succ {φ : E ⟶ F} {i : κ} {k : ℕ} (s : InitialPageStageMap φ i k) :
    InitialPageStageMap φ i (k + 1) := by
  let sE := initialPageStage E i k
  let sF := initialPageStage F i k
  let α := φ.hom (r₀ + k) (by omega)
  let m : pullback sE.proj ((E.page (r₀ + k) (by omega)).iCycles i) ⟶
      pullback sF.proj ((F.page (r₀ + k) (by omega)).iCycles i) := pullback.lift
    (pullback.fst sE.proj ((E.page (r₀ + k) (by omega)).iCycles i) ≫ s.hom)
    (pullback.snd sE.proj ((E.page (r₀ + k) (by omega)).iCycles i) ≫ cyclesMap α i)
    (by
      rw [Category.assoc, s.proj, Category.assoc, cyclesMap_i,
        ← Category.assoc, pullback.condition, Category.assoc])
  refine { hom := m, incl := ?_, proj := ?_ }
  · change m ≫ (pullback.fst sF.proj ((F.page (r₀ + k) (by omega)).iCycles i) ≫
        sF.incl) =
      (pullback.fst sE.proj ((E.page (r₀ + k) (by omega)).iCycles i) ≫ sE.incl) ≫
        (φ.hom (r₀ + (0 : ℕ)) (by omega)).f i
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, s.incl, Category.assoc]
  · change m ≫ (pullback.snd sF.proj ((F.page (r₀ + k) (by omega)).iCycles i) ≫
        (F.page (r₀ + k) (by omega)).homologyπ i ≫
          (F.iso (r₀ + k) (r₀ + ((k + 1 : ℕ) : ℤ)) i (by omega) (by omega)).hom) =
      (pullback.snd sE.proj ((E.page (r₀ + k) (by omega)).iCycles i) ≫
        (E.page (r₀ + k) (by omega)).homologyπ i ≫
          (E.iso (r₀ + k) (r₀ + ((k + 1 : ℕ) : ℤ)) i (by omega) (by omega)).hom) ≫
        (φ.hom (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).f i
    rw [← Category.assoc, pullback.lift_snd, Category.assoc,
      ← homologyπ_naturality_assoc, φ.comm, Category.assoc]

end InitialPageStageMap

/-- The canonical stage map of a spectral-sequence morphism, at every page offset. -/
def initialPageStageMap (φ : E ⟶ F) (i : κ) : ∀ k : ℕ, InitialPageStageMap φ i k
  | 0 =>
      { hom := (φ.hom (r₀ + (0 : ℕ)) (by omega)).f i
        incl := by simp only [initialPageStage, Category.comp_id, Category.id_comp]
        proj := by simp only [initialPageStage, Category.comp_id, Category.id_comp] }
  | k + 1 => (initialPageStageMap φ i k).succ

@[reassoc]
theorem initialPageStageMap_incl (φ : E ⟶ F) (i : κ) (k : ℕ) :
    (initialPageStageMap φ i k).hom ≫ (initialPageStage F i k).incl =
      (initialPageStage E i k).incl ≫ (φ.hom (r₀ + (0 : ℕ)) (by omega)).f i :=
  (initialPageStageMap φ i k).incl

@[reassoc]
theorem initialPageStageMap_proj (φ : E ⟶ F) (i : κ) (k : ℕ) :
    (initialPageStageMap φ i k).hom ≫ (initialPageStage F i k).proj =
      (initialPageStage E i k).proj ≫ (φ.hom (r₀ + k) (by omega)).f i :=
  (initialPageStageMap φ i k).proj

@[simp]
theorem initialPageStageMap_id (E : SpectralSequence C c r₀) (i : κ) (k : ℕ) :
    (initialPageStageMap (𝟙 E) i k).hom = 𝟙 (initialPageStage E i k).obj := by
  letI : Mono (initialPageStage E i k).incl := (initialPageStage E i k).mono_incl
  apply (cancel_mono (initialPageStage E i k).incl).1
  simp only [initialPageStageMap_incl, id_hom, HomologicalComplex.id_f,
    Category.comp_id, Category.id_comp]

@[simp]
theorem initialPageStageMap_comp (φ : E ⟶ F) (ψ : F ⟶ G) (i : κ) (k : ℕ) :
    (initialPageStageMap (φ ≫ ψ) i k).hom =
      (initialPageStageMap φ i k).hom ≫ (initialPageStageMap ψ i k).hom := by
  letI : Mono (initialPageStage G i k).incl := (initialPageStage G i k).mono_incl
  apply (cancel_mono (initialPageStage G i k).incl).1
  simp only [Category.assoc, initialPageStageMap_incl, initialPageStageMap_incl_assoc,
    comp_hom, HomologicalComplex.comp_f]

/-- The canonical comparison of a page term under a spectral-sequence isomorphism. -/
def pageTermIso (e : E ≅ F) (r : ℤ) (hr : r₀ ≤ r) (i : κ) :
    (E.page r hr).X i ≅ (F.page r hr).X i :=
  ((pageFunctor C c r₀ r hr) ⋙ HomologicalComplex.eval C (c r) i).mapIso e

@[simp]
theorem pageTermIso_hom (e : E ≅ F) (r : ℤ) (hr : r₀ ≤ r) (i : κ) :
    (pageTermIso e r hr i).hom = (e.hom.hom r hr).f i := rfl

/-- The whole recursive stage comparison, earned from the actual stage maps. -/
def initialPageStageIso (e : E ≅ F) (i : κ) (k : ℕ) :
    (initialPageStage E i k).obj ≅ (initialPageStage F i k).obj where
  hom := (initialPageStageMap e.hom i k).hom
  inv := (initialPageStageMap e.inv i k).hom
  hom_inv_id := by
    rw [← initialPageStageMap_comp, e.hom_inv_id, initialPageStageMap_id]
  inv_hom_id := by
    rw [← initialPageStageMap_comp, e.inv_hom_id, initialPageStageMap_id]

/-- The stage comparison preserves the inclusion into the same transported initial page. -/
@[reassoc]
theorem initialPageStageIso_incl (e : E ≅ F) (i : κ) (k : ℕ) :
    (initialPageStageIso e i k).hom ≫ (initialPageStage F i k).incl =
      (initialPageStage E i k).incl ≫ (pageTermIso e (r₀ + (0 : ℕ)) (by omega) i).hom :=
  initialPageStageMap_incl e.hom i k

/-- The stage comparison preserves the original projection to the current page. -/
@[reassoc]
theorem initialPageStageIso_proj (e : E ≅ F) (i : κ) (k : ℕ) :
    (initialPageStageIso e i k).hom ≫ (initialPageStage F i k).proj =
      (initialPageStage E i k).proj ≫ (pageTermIso e (r₀ + k) (by omega) i).hom :=
  initialPageStageMap_proj e.hom i k

/-- The actual boundary kernel comparison, from the original stage projection square. -/
def initialPageBoundaryKernelIso (e : E ≅ F) (i : κ) (k : ℕ) :
    kernel (initialPageStage E i k).proj ≅ kernel (initialPageStage F i k).proj :=
  kernel.mapIso (initialPageStage E i k).proj (initialPageStage F i k).proj
    (initialPageStageIso e i k) (pageTermIso e (r₀ + k) (by omega) i)
    (initialPageStageIso_proj e i k).symm

/-- The boundary kernel comparison also preserves the inclusion into the initial page. -/
@[reassoc]
theorem initialPageBoundaryKernelIso_incl (e : E ≅ F) (i : κ) (k : ℕ) :
    (initialPageBoundaryKernelIso e i k).hom ≫
        kernel.ι (initialPageStage F i k).proj ≫ (initialPageStage F i k).incl =
      kernel.ι (initialPageStage E i k).proj ≫ (initialPageStage E i k).incl ≫
        (pageTermIso e (r₀ + (0 : ℕ)) (by omega) i).hom := by
  dsimp only [initialPageBoundaryKernelIso, kernel.mapIso, kernel.map]
  rw [← Category.assoc, kernel.lift_ι, Category.assoc, initialPageStageIso_incl]

/-- The actual finite cycle subobject transports through the initial page isomorphism. -/
theorem initialPageCycleSubobject_map (e : E ≅ F) (i : κ) (k : ℕ) :
    (Subobject.map (pageTermIso e (r₀ + (0 : ℕ)) (by omega) i).hom).obj
        (initialPageCycleSubobject E i k) = initialPageCycleSubobject F i k := by
  letI : Mono (initialPageStage E i k).incl := (initialPageStage E i k).mono_incl
  letI : Mono (initialPageStage F i k).incl := (initialPageStage F i k).mono_incl
  change (Subobject.map (pageTermIso e (r₀ + (0 : ℕ)) (by omega) i).hom).obj
      (Subobject.mk (initialPageStage E i k).incl) =
    Subobject.mk (initialPageStage F i k).incl
  rw [Subobject.map_mk]
  exact Subobject.mk_eq_mk_of_comm _ _ (initialPageStageIso e i k)
    (initialPageStageIso_incl e i k)

/-- The actual finite boundary subobject transports through the same initial page isomorphism. -/
theorem initialPageBoundarySubobject_map (e : E ≅ F) (i : κ) (k : ℕ) :
    (Subobject.map (pageTermIso e (r₀ + (0 : ℕ)) (by omega) i).hom).obj
        (initialPageBoundarySubobject E i k) = initialPageBoundarySubobject F i k := by
  letI : Mono (initialPageStage E i k).incl := (initialPageStage E i k).mono_incl
  letI : Mono (initialPageStage F i k).incl := (initialPageStage F i k).mono_incl
  change (Subobject.map (pageTermIso e (r₀ + (0 : ℕ)) (by omega) i).hom).obj
      (Subobject.mk (kernel.ι (initialPageStage E i k).proj ≫ (initialPageStage E i k).incl)) =
    Subobject.mk (kernel.ι (initialPageStage F i k).proj ≫ (initialPageStage F i k).incl)
  rw [Subobject.map_mk]
  exact Subobject.mk_eq_mk_of_comm _ _ (initialPageBoundaryKernelIso e i k)
    (by simpa only [Category.assoc] using (initialPageBoundaryKernelIso_incl e i k))

end CategoryTheory.SpectralSequence
