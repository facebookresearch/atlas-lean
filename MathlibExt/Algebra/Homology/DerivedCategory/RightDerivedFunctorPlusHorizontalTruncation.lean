/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua, OpenAI Codex

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusVerticalTruncation

/-!
# The connective horizontal truncation map for a right derived functor

For a connective derived object, its upper truncation in degree zero is the single
object on its zeroth cohomology. The actual inclusion into the original object induces
the horizontal truncation map after applying the right derived functor. The ordinary
right-derived singleton comparison supplies its source in every nonnegative degree.
-/

@[expose] public section

noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory.Plus

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]

/-- For a connective object, the canonical degree-zero singleton is its actual upper
truncation. The inverse lower-truncation projection is earned from connectivity. -/
def singleH0TruncLEIso (K : Plus C) [K.IsGE 0] :
    (singleFunctor C 0).obj ((homologyFunctor C 0).obj K) ≅
      (TStructure.t.truncLE 0).obj K :=
  ((truncGELTIsoHomologyFunctorCompSingleFunctor 0).app K).symm ≪≫
    (asIso ((TStructure.t.truncGEπ 0).app ((TStructure.t.truncLT 1).obj K))).symm

/-- The singleton-to-upper-truncation isomorphism retains the actual canonical
singleton comparison when postcomposed with the original lower projection. -/
@[reassoc]
theorem singleH0TruncLEIso_hom_comp_projection (K : Plus C) [K.IsGE 0] :
    (singleH0TruncLEIso K).hom ≫
        (TStructure.t.truncGEπ 0).app ((TStructure.t.truncLT 1).obj K) =
      (truncGELTIsoHomologyFunctorCompSingleFunctor 0).inv.app K := by
  let π := (TStructure.t.truncGEπ 0).app ((TStructure.t.truncLT 1).obj K)
  let e := asIso π
  let s : (singleFunctor C 0).obj ((homologyFunctor C 0).obj K) ⟶
      (TStructure.t.truncGE 0).obj ((TStructure.t.truncLT 1).obj K) :=
    (truncGELTIsoHomologyFunctorCompSingleFunctor 0).inv.app K
  have h : (s ≫ e.inv) ≫ e.hom = s :=
    (Category.assoc s e.inv e.hom).trans
      ((congrArg (fun q => s ≫ q) e.inv_hom_id).trans (Category.comp_id s))
  simpa only [singleH0TruncLEIso, Iso.trans_hom, Iso.symm_hom, NatIso.app_inv,
    s, e, π, asIso_hom, Triangulated.TStructure.truncLE,
    Triangulated.TStructure.truncGELT, Functor.id_obj, Functor.comp_obj, zero_add] using! h

/-- The actual singleton-to-upper-truncation isomorphism is natural on connective inputs. -/
@[reassoc]
theorem singleH0TruncLEIso_naturality {K L : Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (singleFunctor C 0).map ((homologyFunctor C 0).map f) ≫ (singleH0TruncLEIso L).hom =
      (singleH0TruncLEIso K).hom ≫ (TStructure.t.truncLE 0).map f := by
  let πK := (TStructure.t.truncGEπ 0).app ((TStructure.t.truncLT 1).obj K)
  let πL := (TStructure.t.truncGEπ 0).app ((TStructure.t.truncLT 1).obj L)
  have hπ : (TStructure.t.truncLT 1).map f ≫ πL =
      πK ≫ (TStructure.t.truncGELT 0 1).map f := by
    simpa only [πK, πL, Functor.id_map, Functor.comp_map] using!
      (TStructure.t.truncGEπ 0).naturality ((TStructure.t.truncLT 1).map f)
  have he : (singleFunctor C 0).map ((homologyFunctor C 0).map f) ≫
      (truncGELTIsoHomologyFunctorCompSingleFunctor 0).inv.app L =
        (truncGELTIsoHomologyFunctorCompSingleFunctor 0).inv.app K ≫
          (TStructure.t.truncGELT 0 1).map f := by
    simpa only [Functor.comp_map, zero_add] using!
      (truncGELTIsoHomologyFunctorCompSingleFunctor (C := C) 0).inv.naturality f
  apply (cancel_mono πL).1
  calc
    _ = (singleFunctor C 0).map ((homologyFunctor C 0).map f) ≫
        (truncGELTIsoHomologyFunctorCompSingleFunctor 0).inv.app L := by
      simpa only [πL, Category.assoc, Triangulated.TStructure.truncLE,
        Triangulated.TStructure.truncGELT, Functor.id_obj, Functor.comp_obj, zero_add] using!
        congrArg (fun q => (singleFunctor C 0).map ((homologyFunctor C 0).map f) ≫ q)
          (singleH0TruncLEIso_hom_comp_projection L)
    _ = (truncGELTIsoHomologyFunctorCompSingleFunctor 0).inv.app K ≫
        (TStructure.t.truncGELT 0 1).map f := he
    _ = ((singleH0TruncLEIso K).hom ≫ πK) ≫ (TStructure.t.truncGELT 0 1).map f :=
      congrArg (fun q => q ≫ (TStructure.t.truncGELT 0 1).map f)
        (singleH0TruncLEIso_hom_comp_projection K).symm
    _ = (singleH0TruncLEIso K).hom ≫ (πK ≫ (TStructure.t.truncGELT 0 1).map f) :=
      Category.assoc _ _ _
    _ = (singleH0TruncLEIso K).hom ≫ ((TStructure.t.truncLT 1).map f ≫ πL) :=
      congrArg (fun q => (singleH0TruncLEIso K).hom ≫ q) hπ.symm
    _ = _ := (Category.assoc _ _ _).symm

/-- The canonical horizontal input map `H⁰(K)[0] ⟶ τ≤0 K ⟶ K` for connective `K`. -/
def singleH0Inclusion (K : Plus C) [K.IsGE 0] :
    (singleFunctor C 0).obj ((homologyFunctor C 0).obj K) ⟶ K :=
  (singleH0TruncLEIso K).hom ≫ (TStructure.t.truncLEι 0).app K

/-- The actual horizontal input maps commute with every connective input morphism. -/
@[reassoc]
theorem singleH0Inclusion_naturality {K L : Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (singleFunctor C 0).map ((homologyFunctor C 0).map f) ≫ singleH0Inclusion L =
      singleH0Inclusion K ≫ f := by
  unfold singleH0Inclusion
  calc
    _ = ((singleFunctor C 0).map ((homologyFunctor C 0).map f) ≫
        (singleH0TruncLEIso L).hom) ≫ (TStructure.t.truncLEι 0).app L :=
      (Category.assoc _ _ _).symm
    _ = ((singleH0TruncLEIso K).hom ≫ (TStructure.t.truncLE 0).map f) ≫
        (TStructure.t.truncLEι 0).app L :=
      congrArg (fun q => q ≫ (TStructure.t.truncLEι 0).app L)
        (singleH0TruncLEIso_naturality f)
    _ = (singleH0TruncLEIso K).hom ≫
        ((TStructure.t.truncLE 0).map f ≫ (TStructure.t.truncLEι 0).app L) := Category.assoc _ _ _
    _ = (singleH0TruncLEIso K).hom ≫ ((TStructure.t.truncLEι 0).app K ≫ f) :=
      congrArg (fun q => (singleH0TruncLEIso K).hom ≫ q)
        ((TStructure.t.truncLEι 0).naturality f)
    _ = _ := (Category.assoc _ _ _).symm

/-- Postcomposing the actual connective singleton inclusion with the degree-zero lower
projection is the native interval inclusion after the canonical singleton comparison. -/
@[reassoc]
theorem singleH0Inclusion_comp_truncGEπ (K : Plus C) [K.IsGE 0] :
    singleH0Inclusion K ≫ (TStructure.t.truncGEπ 0).app K =
      (truncGELTIsoHomologyFunctorCompSingleFunctor 0).inv.app K ≫
        (TStructure.t.truncGE 0).map ((TStructure.t.truncLTι 1).app K) := by
  have h := (TStructure.t.truncGEπ 0).naturality ((TStructure.t.truncLTι 1).app K)
  unfold singleH0Inclusion
  calc
    _ = (singleH0TruncLEIso K).hom ≫
        ((TStructure.t.truncLTι 1).app K ≫ (TStructure.t.truncGEπ 0).app K) :=
      Category.assoc _ _ _
    _ = (singleH0TruncLEIso K).hom ≫
        ((TStructure.t.truncGEπ 0).app ((TStructure.t.truncLT 1).obj K) ≫
          (TStructure.t.truncGE 0).map ((TStructure.t.truncLTι 1).app K)) :=
      congrArg (fun q => (singleH0TruncLEIso K).hom ≫ q) h
    _ = ((singleH0TruncLEIso K).hom ≫
        (TStructure.t.truncGEπ 0).app ((TStructure.t.truncLT 1).obj K)) ≫
          (TStructure.t.truncGE 0).map ((TStructure.t.truncLTι 1).app K) :=
      (Category.assoc _ _ _).symm
    _ = _ := congrArg
      (fun q => q ≫ (TStructure.t.truncGE 0).map ((TStructure.t.truncLTι 1).app K))
      (singleH0TruncLEIso_hom_comp_projection K)

/-- The connective horizontal inclusion factors through the actual `[0,top)` interval
and the inverse of the original degree-zero truncation projection. -/
theorem singleH0Inclusion_eq_interval (K : Plus C) [K.IsGE 0] :
    singleH0Inclusion K =
      (truncGELTIsoHomologyFunctorCompSingleFunctor 0).inv.app K ≫
        (TStructure.t.truncGE 0).map ((TStructure.t.truncLTι 1).app K) ≫
          inv ((TStructure.t.truncGEπ 0).app K) := by
  apply (cancel_mono ((TStructure.t.truncGEπ 0).app K)).1
  calc
    _ = (truncGELTIsoHomologyFunctorCompSingleFunctor 0).inv.app K ≫
        (TStructure.t.truncGE 0).map ((TStructure.t.truncLTι 1).app K) :=
      singleH0Inclusion_comp_truncGEπ K
    _ = _ := by
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end DerivedCategory.Plus

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The actual horizontal truncation map `RⁿF(H⁰K) ⟶ Hⁿ(R⁺F K)` for connective `K`,
using the ordinary singleton comparison and the canonical upper-truncation inclusion. -/
def rightDerivedFunctorPlusHorizontalEdge (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (F.rightDerived n).obj ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ⟶
      (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).obj (F.rightDerivedFunctorPlus.obj K) :=
  (F.rightDerivedFunctorPlusSingleIso n).inv.app
      ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ≫
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
      (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.singleH0Inclusion K))

/-- Naturality of the horizontal truncation map as equality of the actual morphisms. -/
@[reassoc]
theorem rightDerivedFunctorPlusHorizontalEdge_naturality (n : ℕ)
    {K L : DerivedCategory.Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (F.rightDerived n).map ((DerivedCategory.Plus.homologyFunctor C 0).map f) ≫
        F.rightDerivedFunctorPlusHorizontalEdge n L =
      F.rightDerivedFunctorPlusHorizontalEdge n K ≫
        (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map (F.rightDerivedFunctorPlus.map f) := by
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  let e := F.rightDerivedFunctorPlusSingleIso n
  have he := e.inv.naturality ((DerivedCategory.Plus.homologyFunctor C 0).map f)
  have hm : P.map ((DerivedCategory.Plus.singleFunctor C 0).map
      ((DerivedCategory.Plus.homologyFunctor C 0).map f)) ≫
        P.map (DerivedCategory.Plus.singleH0Inclusion L) =
      P.map (DerivedCategory.Plus.singleH0Inclusion K) ≫ P.map f :=
    (P.map_comp _ _).symm.trans
      ((P.congr_map (DerivedCategory.Plus.singleH0Inclusion_naturality f)).trans (P.map_comp _ _))
  unfold rightDerivedFunctorPlusHorizontalEdge
  calc
    _ = ((F.rightDerived n).map ((DerivedCategory.Plus.homologyFunctor C 0).map f) ≫
        e.inv.app ((DerivedCategory.Plus.homologyFunctor C 0).obj L)) ≫
          P.map (DerivedCategory.Plus.singleH0Inclusion L) := (Category.assoc _ _ _).symm
    _ = (e.inv.app ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ≫
        P.map ((DerivedCategory.Plus.singleFunctor C 0).map
          ((DerivedCategory.Plus.homologyFunctor C 0).map f))) ≫
            P.map (DerivedCategory.Plus.singleH0Inclusion L) :=
      congrArg (fun q => q ≫ P.map (DerivedCategory.Plus.singleH0Inclusion L)) he
    _ = e.inv.app ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ≫
        (P.map ((DerivedCategory.Plus.singleFunctor C 0).map
          ((DerivedCategory.Plus.homologyFunctor C 0).map f)) ≫
            P.map (DerivedCategory.Plus.singleH0Inclusion L)) := Category.assoc _ _ _
    _ = e.inv.app ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ≫
        (P.map (DerivedCategory.Plus.singleH0Inclusion K) ≫ P.map f) :=
      congrArg (fun q => e.inv.app ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ≫ q) hm
    _ = _ := (Category.assoc _ _ _).symm

end CategoryTheory.Functor
