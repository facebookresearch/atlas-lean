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
    CategoryTheory.inv
      ((tD.truncGEπ n).app (F.mapDerivedCategoryPlus.obj ((tC.truncGE n).obj K)))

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
    haveI : tD.IsGE ((tC.truncGE n ⋙ F.mapDerivedCategoryPlus).obj L) n := by
      change (F.mapDerivedCategoryPlus.obj ((tC.truncGE n).obj L)).IsGE n
      exact F.mapDerivedCategoryPlus_obj_isGE _ n
    apply tD.from_truncGE_obj_ext
    change (tD.truncGEπ n).app (F.mapDerivedCategoryPlus.obj K) ≫
        ((tD.truncGE n).map (F.mapDerivedCategoryPlus.map f) ≫
          F.mapDerivedCategoryPlusTruncGEComparison n L) =
      (tD.truncGEπ n).app (F.mapDerivedCategoryPlus.obj K) ≫
        (F.mapDerivedCategoryPlusTruncGEComparison n K ≫
          F.mapDerivedCategoryPlus.map ((tC.truncGE n).map f))
    calc
      _ = ((tD.truncGEπ n).app (F.mapDerivedCategoryPlus.obj K) ≫
          (tD.truncGE n).map (F.mapDerivedCategoryPlus.map f)) ≫
          F.mapDerivedCategoryPlusTruncGEComparison n L := (Category.assoc _ _ _).symm
      _ = (F.mapDerivedCategoryPlus.map f ≫
          (tD.truncGEπ n).app (F.mapDerivedCategoryPlus.obj L)) ≫
          F.mapDerivedCategoryPlusTruncGEComparison n L :=
        congrArg (fun g => g ≫ F.mapDerivedCategoryPlusTruncGEComparison n L)
          ((tD.truncGEπ n).naturality (F.mapDerivedCategoryPlus.map f)).symm
      _ = F.mapDerivedCategoryPlus.map f ≫
          ((tD.truncGEπ n).app (F.mapDerivedCategoryPlus.obj L) ≫
            F.mapDerivedCategoryPlusTruncGEComparison n L) := Category.assoc _ _ _
      _ = F.mapDerivedCategoryPlus.map f ≫
          F.mapDerivedCategoryPlus.map ((tC.truncGEπ n).app L) :=
        congrArg (fun g => F.mapDerivedCategoryPlus.map f ≫ g)
          (F.mapDerivedCategoryPlusTruncGEComparison_projection n L)
      _ = F.mapDerivedCategoryPlus.map (f ≫ (tC.truncGEπ n).app L) :=
        (F.mapDerivedCategoryPlus.map_comp _ _).symm
      _ = F.mapDerivedCategoryPlus.map
          ((tC.truncGEπ n).app K ≫ (tC.truncGE n).map f) :=
        F.mapDerivedCategoryPlus.congr_map ((tC.truncGEπ n).naturality f)
      _ = F.mapDerivedCategoryPlus.map ((tC.truncGEπ n).app K) ≫
          F.mapDerivedCategoryPlus.map ((tC.truncGE n).map f) :=
        F.mapDerivedCategoryPlus.map_comp _ _
      _ = ((tD.truncGEπ n).app (F.mapDerivedCategoryPlus.obj K) ≫
          F.mapDerivedCategoryPlusTruncGEComparison n K) ≫
          F.mapDerivedCategoryPlus.map ((tC.truncGE n).map f) :=
        congrArg (fun g => g ≫ F.mapDerivedCategoryPlus.map ((tC.truncGE n).map f))
          (F.mapDerivedCategoryPlusTruncGEComparison_projection n K).symm
      _ = _ := Category.assoc _ _ _

/-- Lower truncation commutes naturally with the bounded-below derived functor of `F`. -/
def mapDerivedCategoryPlusTruncGEIso (n : ℤ) :
    F.mapDerivedCategoryPlus ⋙ (DerivedCategory.Plus.TStructure.t (C := D)).truncGE n ≅
      (DerivedCategory.Plus.TStructure.t (C := C)).truncGE n ⋙ F.mapDerivedCategoryPlus := by
  letI : ∀ K, IsIso ((F.mapDerivedCategoryPlusTruncGE n).app K) := fun K => by
    change IsIso (F.mapDerivedCategoryPlusTruncGEComparison n K)
    exact F.mapDerivedCategoryPlusTruncGEComparison_isIso n K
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
  exact CategoryTheory.inv
    ((tD.truncLTι n).app (F.mapDerivedCategoryPlus.obj ((tC.truncLT n).obj K))) ≫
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
    haveI : tD.IsLE ((tC.truncLT n ⋙ F.mapDerivedCategoryPlus).obj K) (n - 1) := by
      change (F.mapDerivedCategoryPlus.obj ((tC.truncLT n).obj K)).IsLE (n - 1)
      exact F.mapDerivedCategoryPlus_obj_isLE _ (n - 1)
    apply tD.to_truncLT_obj_ext
    change (F.mapDerivedCategoryPlus.map ((tC.truncLT n).map f) ≫
        F.mapDerivedCategoryPlusTruncLTComparison n L) ≫
        (tD.truncLTι n).app (F.mapDerivedCategoryPlus.obj L) =
      (F.mapDerivedCategoryPlusTruncLTComparison n K ≫
        (tD.truncLT n).map (F.mapDerivedCategoryPlus.map f)) ≫
        (tD.truncLTι n).app (F.mapDerivedCategoryPlus.obj L)
    calc
      _ = F.mapDerivedCategoryPlus.map ((tC.truncLT n).map f) ≫
          (F.mapDerivedCategoryPlusTruncLTComparison n L ≫
            (tD.truncLTι n).app (F.mapDerivedCategoryPlus.obj L)) := Category.assoc _ _ _
      _ = F.mapDerivedCategoryPlus.map ((tC.truncLT n).map f) ≫
          F.mapDerivedCategoryPlus.map ((tC.truncLTι n).app L) :=
        congrArg (fun g => F.mapDerivedCategoryPlus.map ((tC.truncLT n).map f) ≫ g)
          (F.mapDerivedCategoryPlusTruncLTComparison_inclusion n L)
      _ = F.mapDerivedCategoryPlus.map
          ((tC.truncLT n).map f ≫ (tC.truncLTι n).app L) :=
        (F.mapDerivedCategoryPlus.map_comp _ _).symm
      _ = F.mapDerivedCategoryPlus.map ((tC.truncLTι n).app K ≫ f) :=
        F.mapDerivedCategoryPlus.congr_map ((tC.truncLTι n).naturality f)
      _ = F.mapDerivedCategoryPlus.map ((tC.truncLTι n).app K) ≫
          F.mapDerivedCategoryPlus.map f := F.mapDerivedCategoryPlus.map_comp _ _
      _ = (F.mapDerivedCategoryPlusTruncLTComparison n K ≫
          (tD.truncLTι n).app (F.mapDerivedCategoryPlus.obj K)) ≫
          F.mapDerivedCategoryPlus.map f :=
        congrArg (fun g => g ≫ F.mapDerivedCategoryPlus.map f)
          (F.mapDerivedCategoryPlusTruncLTComparison_inclusion n K).symm
      _ = F.mapDerivedCategoryPlusTruncLTComparison n K ≫
          ((tD.truncLTι n).app (F.mapDerivedCategoryPlus.obj K) ≫
            F.mapDerivedCategoryPlus.map f) := Category.assoc _ _ _
      _ = F.mapDerivedCategoryPlusTruncLTComparison n K ≫
          ((tD.truncLT n).map (F.mapDerivedCategoryPlus.map f) ≫
            (tD.truncLTι n).app (F.mapDerivedCategoryPlus.obj L)) :=
        congrArg (fun g => F.mapDerivedCategoryPlusTruncLTComparison n K ≫ g)
          ((tD.truncLTι n).naturality (F.mapDerivedCategoryPlus.map f)).symm
      _ = _ := (Category.assoc _ _ _).symm

/-- Upper truncation commutes naturally with the bounded-below derived functor of `F`. -/
def mapDerivedCategoryPlusTruncLTIso (n : ℤ) :
    (DerivedCategory.Plus.TStructure.t (C := C)).truncLT n ⋙ F.mapDerivedCategoryPlus ≅
      F.mapDerivedCategoryPlus ⋙ (DerivedCategory.Plus.TStructure.t (C := D)).truncLT n := by
  letI : ∀ K, IsIso ((F.mapDerivedCategoryPlusTruncLT n).app K) := fun K => by
    change IsIso (F.mapDerivedCategoryPlusTruncLTComparison n K)
    exact F.mapDerivedCategoryPlusTruncLTComparison_isIso n K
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
  have hh : (F.mapDerivedCategoryPlusTruncGEIso n).hom.app K =
      F.mapDerivedCategoryPlusTruncGEComparison n K := rfl
  have hc : F.mapDerivedCategoryPlusTruncGEComparison n K ≫
      (F.mapDerivedCategoryPlusTruncGEIso n).inv.app K = 𝟙 _ :=
    (congrArg (fun f => f ≫ (F.mapDerivedCategoryPlusTruncGEIso n).inv.app K)
      hh.symm).trans (Iso.hom_inv_id_app _ _)
  calc
    _ = (((DerivedCategory.Plus.TStructure.t (C := D)).truncGEπ n).app
          (F.mapDerivedCategoryPlus.obj K) ≫
          F.mapDerivedCategoryPlusTruncGEComparison n K) ≫
        (F.mapDerivedCategoryPlusTruncGEIso n).inv.app K :=
      congrArg (fun f => f ≫ (F.mapDerivedCategoryPlusTruncGEIso n).inv.app K)
        (F.mapDerivedCategoryPlusTruncGEComparison_projection n K).symm
    _ = ((DerivedCategory.Plus.TStructure.t (C := D)).truncGEπ n).app
          (F.mapDerivedCategoryPlus.obj K) ≫
        (F.mapDerivedCategoryPlusTruncGEComparison n K ≫
          (F.mapDerivedCategoryPlusTruncGEIso n).inv.app K) := Category.assoc _ _ _
    _ = _ := (congrArg (fun f =>
      ((DerivedCategory.Plus.TStructure.t (C := D)).truncGEπ n).app
        (F.mapDerivedCategoryPlus.obj K) ≫ f) hc).trans (Category.comp_id _)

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
  have hi : ((F.mapDerivedCategoryPlusTruncGEIso a).app
      (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT b).obj K)).inv =
      (F.mapDerivedCategoryPlusTruncGEIso a).inv.app
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT b).obj K) := rfl
  have hh : ((F.mapDerivedCategoryPlusTruncLTIso b).app K).hom =
      (F.mapDerivedCategoryPlusTruncLTIso b).hom.app K := rfl
  rw [hi, hh]
  calc
    _ = (F.mapDerivedCategoryPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ a).app
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT b).obj K)) ≫
        (F.mapDerivedCategoryPlusTruncGEIso a).inv.app
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT b).obj K)) ≫
        ((DerivedCategory.Plus.TStructure.t (C := D)).truncGE a).map
          ((F.mapDerivedCategoryPlusTruncLTIso b).hom.app K) :=
      (Category.assoc _ _ _).symm
    _ = ((DerivedCategory.Plus.TStructure.t (C := D)).truncGEπ a).app
          (F.mapDerivedCategoryPlus.obj
            (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT b).obj K)) ≫
        ((DerivedCategory.Plus.TStructure.t (C := D)).truncGE a).map
          ((F.mapDerivedCategoryPlusTruncLTIso b).hom.app K) :=
      congrArg (fun f => f ≫
        ((DerivedCategory.Plus.TStructure.t (C := D)).truncGE a).map
          ((F.mapDerivedCategoryPlusTruncLTIso b).hom.app K))
        (F.mapDerivedCategoryPlusTruncGEIso_inv_projection a
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT b).obj K))
    _ = _ :=
      ((DerivedCategory.Plus.TStructure.t (C := D)).truncGEπ a).naturality
        ((F.mapDerivedCategoryPlusTruncLTIso b).hom.app K) |>.symm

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
  let e := DerivedCategory.Plus.truncGECompHomologyFunctorIso (C := C) n n le_rfl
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
  haveI : IsIso ((HC ⋙ F).map π) := by
    change IsIso (F.map (HC.map π))
    infer_instance
  haveI : IsIso (HD.map (F.mapDerivedCategoryPlus.map π)) := by
    change IsIso ((F.mapDerivedCategoryPlus ⋙ HD).map π)
    exact (NatIso.isIso_map_iff χ π).2 (by infer_instance)
  have hπm : F.mapDerivedCategoryPlus.map π ≫ m =
      b ≫ (tD.truncGEπ n).app
        ((tD.truncLT (n + 1)).obj (F.mapDerivedCategoryPlus.obj K)) := by
    exact F.mapDerivedCategoryPlusTruncGELTIso_projection n (n + 1) K
  have hb₀ : b = F.mapDerivedCategoryPlusTruncLTComparison (n + 1) K := rfl
  have hb : b ≫ (tD.truncLTι (n + 1)).app (F.mapDerivedCategoryPlus.obj K) =
      F.mapDerivedCategoryPlus.map u :=
    (congrArg (fun f => f ≫
      (tD.truncLTι (n + 1)).app (F.mapDerivedCategoryPlus.obj K)) hb₀).trans
      (F.mapDerivedCategoryPlusTruncLTComparison_inclusion (n + 1) K)
  have hθC : HC.map π ≫
      (DerivedCategory.Plus.truncGELTCompHomologyFunctorIso (C := C) n).hom.app K =
      HC.map u := intervalCohomologyProjection (C := C) n K
  have hθD := intervalCohomologyProjection (C := D) n
    (F.mapDerivedCategoryPlus.obj K)
  have hnπ := χ.hom.naturality π
  change HD.map (F.mapDerivedCategoryPlus.map π) ≫
      χ.hom.app ((tC.truncGE n).obj (L.obj K)) =
    χ.hom.app (L.obj K) ≫ F.map (HC.map π) at hnπ
  have hnu := χ.hom.naturality u
  change HD.map (F.mapDerivedCategoryPlus.map u) ≫ χ.hom.app K =
    χ.hom.app (L.obj K) ≫ F.map (HC.map u) at hnu
  apply (cancel_epi (HD.map (F.mapDerivedCategoryPlus.map π))).mp
  calc
    _ = HD.map (F.mapDerivedCategoryPlus.map π ≫ m) ≫
        (DerivedCategory.Plus.truncGELTCompHomologyFunctorIso (C := D) n).hom.app
          (F.mapDerivedCategoryPlus.obj K) ≫ χ.hom.app K :=
      (HD.map_comp_assoc _ _ _).symm
    _ = HD.map (b ≫
        (tD.truncGEπ n).app ((tD.truncLT (n + 1)).obj
          (F.mapDerivedCategoryPlus.obj K))) ≫
        (DerivedCategory.Plus.truncGELTCompHomologyFunctorIso (C := D) n).hom.app
          (F.mapDerivedCategoryPlus.obj K) ≫ χ.hom.app K :=
      congrArg (fun f => HD.map f ≫
        (DerivedCategory.Plus.truncGELTCompHomologyFunctorIso (C := D) n).hom.app
          (F.mapDerivedCategoryPlus.obj K) ≫ χ.hom.app K) hπm
    _ = HD.map b ≫ HD.map
        ((tD.truncGEπ n).app ((tD.truncLT (n + 1)).obj
          (F.mapDerivedCategoryPlus.obj K))) ≫
        (DerivedCategory.Plus.truncGELTCompHomologyFunctorIso (C := D) n).hom.app
          (F.mapDerivedCategoryPlus.obj K) ≫ χ.hom.app K := HD.map_comp_assoc _ _ _
    _ = HD.map b ≫
        HD.map ((tD.truncLTι (n + 1)).app (F.mapDerivedCategoryPlus.obj K)) ≫
        χ.hom.app K := by
      simpa only [Category.assoc] using
        congrArg (fun f => HD.map b ≫ f ≫ χ.hom.app K) hθD
    _ = HD.map (b ≫ (tD.truncLTι (n + 1)).app
        (F.mapDerivedCategoryPlus.obj K)) ≫ χ.hom.app K :=
      (HD.map_comp_assoc _ _ _).symm
    _ = HD.map (F.mapDerivedCategoryPlus.map u) ≫ χ.hom.app K :=
      congrArg (fun f => HD.map f ≫ χ.hom.app K) hb
    _ = χ.hom.app (L.obj K) ≫ F.map (HC.map u) := hnu
    _ = χ.hom.app (L.obj K) ≫ F.map
        (HC.map π ≫
          (DerivedCategory.Plus.truncGELTCompHomologyFunctorIso (C := C) n).hom.app K) :=
      congrArg (fun f => χ.hom.app (L.obj K) ≫ F.map f) hθC.symm
    _ = (χ.hom.app (L.obj K) ≫ F.map (HC.map π)) ≫
        F.map ((DerivedCategory.Plus.truncGELTCompHomologyFunctorIso (C := C) n).hom.app K) :=
      (congrArg (fun f => χ.hom.app (L.obj K) ≫ f) (F.map_comp _ _)).trans
        (Category.assoc _ _ _).symm
    _ = (HD.map (F.mapDerivedCategoryPlus.map π) ≫
        χ.hom.app ((tC.truncGE n).obj (L.obj K))) ≫
        F.map ((DerivedCategory.Plus.truncGELTCompHomologyFunctorIso (C := C) n).hom.app K) :=
      congrArg (fun f => f ≫
        F.map ((DerivedCategory.Plus.truncGELTCompHomologyFunctorIso (C := C) n).hom.app K))
        hnπ.symm
    _ = _ := by
      exact Category.assoc _ _ _

end CategoryTheory.Functor
