/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExactFunctorPlus
public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact

meta import Lean.Elab.Tactic.Omega

/-!
# Exact functors and truncations on bounded-below derived categories

Let `F : C ⥤ D` be additive and preserve finite limits and finite colimits between
abelian categories. Its bounded-below derived functor is triangulated and commutes
naturally with both lower truncation `τ≥n` and upper truncation `τ<n`.
The comparisons preserve the truncation projections and inclusions, and hence
identify truncation to any integer interval `[a, b)`. For `[n, n + 1)`, this
identification commutes with the degree-`n` homology comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The bounded-below derived functor of an exact functor commutes with integer shifts. -/
instance mapDerivedCategoryPlus_commShift : F.mapDerivedCategoryPlus.CommShift ℤ := by
  dsimp only [mapDerivedCategoryPlus]
  infer_instance

/-- The bounded-below derived functor of an exact functor preserves distinguished triangles. -/
instance mapDerivedCategoryPlus_isTriangulated : F.mapDerivedCategoryPlus.IsTriangulated := by
  dsimp only [mapDerivedCategoryPlus]
  infer_instance

private theorem lowerTruncationMappedProjection_isIso (n : ℤ)
    (K : DerivedCategory.Plus C) :
    IsIso (((DerivedCategory.Plus.TStructure.t (C := D)).truncGE n).map
      (F.mapDerivedCategoryPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).app K))) := by
  let tC := DerivedCategory.Plus.TStructure.t (C := C)
  let tD := DerivedCategory.Plus.TStructure.t (C := D)
  let T := F.mapDerivedCategoryPlus.mapTriangle.obj ((tC.triangleLTGE n).obj K)
  have hT := F.mapDerivedCategoryPlus.map_distinguished ((tC.triangleLTGE n).obj K)
    (tC.triangleLTGE_distinguished n K)
  have hLE : tD.IsLE T.obj₁ (n - 1) := by
    change (F.mapDerivedCategoryPlus.obj ((tC.truncLT n).obj K)).IsLE (n - 1)
    exact F.mapDerivedCategoryPlus_obj_isLE _ (n - 1)
  change IsIso ((tD.truncGE n).map T.mor₂)
  exact tD.isIso₂_truncGE_map_of_isLE T hT (n - 1) n (by omega) hLE

/-- The lower-truncation comparison is built from the native mapped middle
map and the earned invertible target projection. -/
def mapDerivedCategoryPlusTruncGEComparison (n : ℤ) (K : DerivedCategory.Plus C) :
    ((DerivedCategory.Plus.TStructure.t (C := D)).truncGE n).obj
        (F.mapDerivedCategoryPlus.obj K) ⟶
      F.mapDerivedCategoryPlus.obj
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).obj K) := by
  let tC := DerivedCategory.Plus.TStructure.t (C := C)
  let tD := DerivedCategory.Plus.TStructure.t (C := D)
  haveI : (F.mapDerivedCategoryPlus.obj ((tC.truncGE n).obj K)).IsGE n :=
    F.mapDerivedCategoryPlus_obj_isGE _ n
  exact (tD.truncGE n).map (F.mapDerivedCategoryPlus.map ((tC.truncGEπ n).app K)) ≫
    inv ((tD.truncGEπ n).app (F.mapDerivedCategoryPlus.obj ((tC.truncGE n).obj K)))

/-- Both comparison factors are invertible by the actual truncation triangle and bounds. -/
instance mapDerivedCategoryPlusTruncGEComparison_isIso (n : ℤ)
    (K : DerivedCategory.Plus C) :
    IsIso (F.mapDerivedCategoryPlusTruncGEComparison n K) := by
  haveI := lowerTruncationMappedProjection_isIso F n K
  haveI : (F.mapDerivedCategoryPlus.obj
      (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).obj K)).IsGE n :=
    F.mapDerivedCategoryPlus_obj_isGE _ n
  dsimp only [mapDerivedCategoryPlusTruncGEComparison]
  infer_instance

/-- The comparison recovers the original mapped lower projection. -/
@[reassoc]
theorem mapDerivedCategoryPlusTruncGEComparison_projection (n : ℤ)
    (K : DerivedCategory.Plus C) :
    ((DerivedCategory.Plus.TStructure.t (C := D)).truncGEπ n).app
        (F.mapDerivedCategoryPlus.obj K) ≫ F.mapDerivedCategoryPlusTruncGEComparison n K =
      F.mapDerivedCategoryPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).app K) := by
  let tC := DerivedCategory.Plus.TStructure.t (C := C)
  let tD := DerivedCategory.Plus.TStructure.t (C := D)
  haveI : (F.mapDerivedCategoryPlus.obj ((tC.truncGE n).obj K)).IsGE n :=
    F.mapDerivedCategoryPlus_obj_isGE _ n
  dsimp only [mapDerivedCategoryPlusTruncGEComparison]
  rw [← Category.assoc, ← (tD.truncGEπ n).naturality,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Native lower truncation commutes with the same exact derived functor. -/
def mapDerivedCategoryPlusTruncGE (n : ℤ) :
    F.mapDerivedCategoryPlus ⋙ (DerivedCategory.Plus.TStructure.t (C := D)).truncGE n ⟶
      (DerivedCategory.Plus.TStructure.t (C := C)).truncGE n ⋙ F.mapDerivedCategoryPlus where
  app K := F.mapDerivedCategoryPlusTruncGEComparison n K
  naturality {K L} f := by
    let tC := DerivedCategory.Plus.TStructure.t (C := C)
    let tD := DerivedCategory.Plus.TStructure.t (C := D)
    haveI : (F.mapDerivedCategoryPlus.obj ((tC.truncGE n).obj L)).IsGE n :=
      F.mapDerivedCategoryPlus_obj_isGE _ n
    apply tD.from_truncGE_obj_ext
    rw [← Category.assoc, ← (tD.truncGEπ n).naturality, Category.assoc,
      mapDerivedCategoryPlusTruncGEComparison_projection,
      ← Category.assoc, mapDerivedCategoryPlusTruncGEComparison_projection,
      ← F.mapDerivedCategoryPlus.map_comp, ← F.mapDerivedCategoryPlus.map_comp]
    exact F.mapDerivedCategoryPlus.congr_map ((tC.truncGEπ n).naturality f)

/-- Lower truncation commutes naturally with the bounded-below derived functor of `F`. -/
def mapDerivedCategoryPlusTruncGEIso (n : ℤ) :
    F.mapDerivedCategoryPlus ⋙ (DerivedCategory.Plus.TStructure.t (C := D)).truncGE n ≅
      (DerivedCategory.Plus.TStructure.t (C := C)).truncGE n ⋙ F.mapDerivedCategoryPlus := by
  haveI : IsIso (F.mapDerivedCategoryPlusTruncGE n) :=
    NatIso.isIso_of_isIso_app (F.mapDerivedCategoryPlusTruncGE n)
  exact asIso (F.mapDerivedCategoryPlusTruncGE n)

private theorem upperTruncationMappedInclusion_isIso (n : ℤ)
    (K : DerivedCategory.Plus C) :
    IsIso (((DerivedCategory.Plus.TStructure.t (C := D)).truncLT n).map
      (F.mapDerivedCategoryPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncLTι n).app K))) := by
  let tC := DerivedCategory.Plus.TStructure.t (C := C)
  let tD := DerivedCategory.Plus.TStructure.t (C := D)
  let T := F.mapDerivedCategoryPlus.mapTriangle.obj ((tC.triangleLTGE n).obj K)
  have hT := F.mapDerivedCategoryPlus.map_distinguished ((tC.triangleLTGE n).obj K)
    (tC.triangleLTGE_distinguished n K)
  have hGE : tD.IsGE T.obj₃ n := by
    change (F.mapDerivedCategoryPlus.obj ((tC.truncGE n).obj K)).IsGE n
    exact F.mapDerivedCategoryPlus_obj_isGE _ n
  change IsIso ((tD.truncLT n).map T.mor₁)
  exact tD.isIso₁_truncLT_map_of_isGE T hT n hGE

/-- The upper-truncation comparison uses the original mapped inclusion and
the invertible inclusion of the earned bounded source. -/
def mapDerivedCategoryPlusTruncLTComparison (n : ℤ) (K : DerivedCategory.Plus C) :
    F.mapDerivedCategoryPlus.obj
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT n).obj K) ⟶
      ((DerivedCategory.Plus.TStructure.t (C := D)).truncLT n).obj
        (F.mapDerivedCategoryPlus.obj K) := by
  let tC := DerivedCategory.Plus.TStructure.t (C := C)
  let tD := DerivedCategory.Plus.TStructure.t (C := D)
  haveI : (F.mapDerivedCategoryPlus.obj ((tC.truncLT n).obj K)).IsLE (n - 1) :=
    F.mapDerivedCategoryPlus_obj_isLE _ (n - 1)
  exact inv ((tD.truncLTι n).app (F.mapDerivedCategoryPlus.obj ((tC.truncLT n).obj K))) ≫
    (tD.truncLT n).map (F.mapDerivedCategoryPlus.map ((tC.truncLTι n).app K))

instance mapDerivedCategoryPlusTruncLTComparison_isIso (n : ℤ)
    (K : DerivedCategory.Plus C) :
    IsIso (F.mapDerivedCategoryPlusTruncLTComparison n K) := by
  haveI := upperTruncationMappedInclusion_isIso F n K
  haveI : (F.mapDerivedCategoryPlus.obj
      (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT n).obj K)).IsLE (n - 1) :=
    F.mapDerivedCategoryPlus_obj_isLE _ (n - 1)
  dsimp only [mapDerivedCategoryPlusTruncLTComparison]
  infer_instance

/-- The upper comparison retains the original upper-truncation inclusion. -/
@[reassoc]
theorem mapDerivedCategoryPlusTruncLTComparison_inclusion (n : ℤ)
    (K : DerivedCategory.Plus C) :
    F.mapDerivedCategoryPlusTruncLTComparison n K ≫
        ((DerivedCategory.Plus.TStructure.t (C := D)).truncLTι n).app
          (F.mapDerivedCategoryPlus.obj K) =
      F.mapDerivedCategoryPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncLTι n).app K) := by
  let tC := DerivedCategory.Plus.TStructure.t (C := C)
  let tD := DerivedCategory.Plus.TStructure.t (C := D)
  haveI : (F.mapDerivedCategoryPlus.obj ((tC.truncLT n).obj K)).IsLE (n - 1) :=
    F.mapDerivedCategoryPlus_obj_isLE _ (n - 1)
  dsimp only [mapDerivedCategoryPlusTruncLTComparison]
  rw [Category.assoc, ← (tD.truncLTι n).naturality,
    ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- The upper comparison is natural for the original exact-functor input map. -/
def mapDerivedCategoryPlusTruncLT (n : ℤ) :
    (DerivedCategory.Plus.TStructure.t (C := C)).truncLT n ⋙ F.mapDerivedCategoryPlus ⟶
      F.mapDerivedCategoryPlus ⋙ (DerivedCategory.Plus.TStructure.t (C := D)).truncLT n where
  app K := F.mapDerivedCategoryPlusTruncLTComparison n K
  naturality {K L} f := by
    let tC := DerivedCategory.Plus.TStructure.t (C := C)
    let tD := DerivedCategory.Plus.TStructure.t (C := D)
    haveI : (F.mapDerivedCategoryPlus.obj ((tC.truncLT n).obj K)).IsLE (n - 1) :=
      F.mapDerivedCategoryPlus_obj_isLE _ (n - 1)
    apply tD.to_truncLT_obj_ext
    rw [Category.assoc, mapDerivedCategoryPlusTruncLTComparison_inclusion,
      Category.assoc, ← (tD.truncLTι n).naturality,
      ← Category.assoc, mapDerivedCategoryPlusTruncLTComparison_inclusion,
      ← F.mapDerivedCategoryPlus.map_comp, ← F.mapDerivedCategoryPlus.map_comp]
    exact F.mapDerivedCategoryPlus.congr_map ((tC.truncLTι n).naturality f)

/-- Upper truncation commutes naturally with the bounded-below derived functor of `F`. -/
def mapDerivedCategoryPlusTruncLTIso (n : ℤ) :
    (DerivedCategory.Plus.TStructure.t (C := C)).truncLT n ⋙ F.mapDerivedCategoryPlus ≅
      F.mapDerivedCategoryPlus ⋙ (DerivedCategory.Plus.TStructure.t (C := D)).truncLT n := by
  haveI : IsIso (F.mapDerivedCategoryPlusTruncLT n) :=
    NatIso.isIso_of_isIso_app (F.mapDerivedCategoryPlusTruncLT n)
  exact asIso (F.mapDerivedCategoryPlusTruncLT n)

/-- The bounded-below derived functor of `F` commutes with truncation to any interval `[a, b)`. -/
def mapDerivedCategoryPlusTruncGELTIso (a b : ℤ) (K : DerivedCategory.Plus C) :
    F.mapDerivedCategoryPlus.obj
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGELT a b).obj K) ≅
      ((DerivedCategory.Plus.TStructure.t (C := D)).truncGELT a b).obj
        (F.mapDerivedCategoryPlus.obj K) :=
  ((F.mapDerivedCategoryPlusTruncGEIso a).app
    (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT b).obj K)).symm ≪≫
  ((DerivedCategory.Plus.TStructure.t (C := D)).truncGE a).mapIso
    ((F.mapDerivedCategoryPlusTruncLTIso b).app K)

/-- The inverse lower comparison retains the same original projection. -/
@[reassoc]
theorem mapDerivedCategoryPlusTruncGEIso_inv_projection (n : ℤ)
    (K : DerivedCategory.Plus C) :
    F.mapDerivedCategoryPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).app K) ≫
      (F.mapDerivedCategoryPlusTruncGEIso n).inv.app K =
        ((DerivedCategory.Plus.TStructure.t (C := D)).truncGEπ n).app
          (F.mapDerivedCategoryPlus.obj K) := by
  rw [← F.mapDerivedCategoryPlusTruncGEComparison_projection, Category.assoc]
  change _ ≫ (F.mapDerivedCategoryPlusTruncGEIso n).hom.app K ≫
      (F.mapDerivedCategoryPlusTruncGEIso n).inv.app K = _
  rw [Iso.hom_inv_id_app, Category.comp_id]

/-- The interval comparison preserves the original middle projection. -/
@[reassoc]
theorem mapDerivedCategoryPlusTruncGELTIso_projection (a b : ℤ)
    (K : DerivedCategory.Plus C) :
    F.mapDerivedCategoryPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ a).app
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT b).obj K)) ≫
      (F.mapDerivedCategoryPlusTruncGELTIso a b K).hom =
        (F.mapDerivedCategoryPlusTruncLTIso b).hom.app K ≫
          ((DerivedCategory.Plus.TStructure.t (C := D)).truncGEπ a).app
            (((DerivedCategory.Plus.TStructure.t (C := D)).truncLT b).obj
              (F.mapDerivedCategoryPlus.obj K)) := by
  simp only [mapDerivedCategoryPlusTruncGELTIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rw [← Category.assoc, mapDerivedCategoryPlusTruncGEIso_inv_projection]
  exact ((DerivedCategory.Plus.TStructure.t (C := D)).truncGEπ a).naturality _ |>.symm

@[reassoc]
private theorem intervalCohomologyProjection (n : ℤ) (K : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.homologyFunctor C n).map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).app
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT (n + 1)).obj K)) ≫
      (DerivedCategory.Plus.truncGELTCompHomologyFunctorIso n).hom.app K =
        (DerivedCategory.Plus.homologyFunctor C n).map
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncLTι (n + 1)).app K) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let H := DerivedCategory.Plus.homologyFunctor C n
  let L := t.truncLT (n + 1)
  let e := DerivedCategory.Plus.truncGECompHomologyFunctorIso n n le_rfl
  have he : e.hom.app (L.obj K) = H.map ((t.truncGEπ n).app (L.obj K)) := by
    change 𝟙 _ ≫ H.map ((t.truncGEπ n).app (L.obj K)) = _
    exact Category.id_comp _
  have hθ : (DerivedCategory.Plus.truncGELTCompHomologyFunctorIso n).hom.app K =
      e.inv.app (L.obj K) ≫ H.map ((t.truncLTι (n + 1)).app K) := by
    change 𝟙 _ ≫ e.inv.app (L.obj K) ≫
      (H.map ((t.truncLTι (n + 1)).app K) ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  rw [hθ, ← he, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

/-- The comparison for `[n, n + 1)` commutes with the degree-`n` homology comparison
and the interval-to-homology isomorphisms. -/
@[reassoc]
theorem mapDerivedCategoryPlusTruncGELTIso_homology (n : ℤ)
    (K : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (F.mapDerivedCategoryPlusTruncGELTIso n (n + 1) K).hom ≫
      (DerivedCategory.Plus.truncGELTCompHomologyFunctorIso n).hom.app
        (F.mapDerivedCategoryPlus.obj K) ≫
      (F.mapDerivedCategoryPlusHomologyIso n).hom.app K =
        (F.mapDerivedCategoryPlusHomologyIso n).hom.app
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGELT n (n + 1)).obj K) ≫
        F.map ((DerivedCategory.Plus.truncGELTCompHomologyFunctorIso n).hom.app K) := by
  let tC := DerivedCategory.Plus.TStructure.t (C := C)
  let tD := DerivedCategory.Plus.TStructure.t (C := D)
  let HC := DerivedCategory.Plus.homologyFunctor C n
  let HD := DerivedCategory.Plus.homologyFunctor D n
  let L := tC.truncLT (n + 1)
  let π := (tC.truncGEπ n).app (L.obj K)
  let u := (tC.truncLTι (n + 1)).app K
  let χ := F.mapDerivedCategoryPlusHomologyIso n
  let m := (F.mapDerivedCategoryPlusTruncGELTIso n (n + 1) K).hom
  let b := (F.mapDerivedCategoryPlusTruncLTIso (n + 1)).hom.app K
  haveI : IsIso (HC.map π) :=
    DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app n n le_rfl (L.obj K)
  haveI : IsIso (HD.map (F.mapDerivedCategoryPlus.map π)) :=
    (NatIso.isIso_map_iff χ π).2 (by infer_instance)
  apply (cancel_epi (HD.map (F.mapDerivedCategoryPlus.map π))).mp
  calc
    _ = HD.map b ≫ HD.map
        ((tD.truncGEπ n).app ((tD.truncLT (n + 1)).obj
          (F.mapDerivedCategoryPlus.obj K))) ≫
        (DerivedCategory.Plus.truncGELTCompHomologyFunctorIso n).hom.app
          (F.mapDerivedCategoryPlus.obj K) ≫ χ.hom.app K := by
      rw [← HD.map_comp_assoc, mapDerivedCategoryPlusTruncGELTIso_projection, HD.map_comp]
    _ = HD.map (F.mapDerivedCategoryPlus.map u) ≫ χ.hom.app K := by
      rw [Category.assoc, intervalCohomologyProjection_assoc, ← HD.map_comp_assoc]
      change HD.map (b ≫ (tD.truncLTι (n + 1)).app
        (F.mapDerivedCategoryPlus.obj K)) ≫ _ = _
      rw [mapDerivedCategoryPlusTruncLTComparison_inclusion]
    _ = χ.hom.app (L.obj K) ≫ F.map (HC.map u) := χ.hom.naturality u
    _ = _ := by
      rw [← Category.assoc, χ.hom.naturality π, Category.assoc,
        ← F.map_comp, intervalCohomologyProjection]

end CategoryTheory.Functor
