/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentPathLastMaximum
import MathlibExt.AlgebraicTopology.SimplicialCategory.EnrichedSingletonHomUnits
import MathlibExt.AlgebraicTopology.SimplicialCategory.EnrichedEqualityTransport

/-!
# Coherent simplices from compatible last-interval maps

In a simplicially enriched category C, a family of maps from last-interval path nerves to Hom(x,
y), compatible with union by a front interval, determines a coherent (n+1)-simplex. Its first
n+1 objects are x and its last object is y; front Hom maps factor through the enriched identity
of x.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.HomFrontFamily
open SimplicialEnrichment PathLastMaximum

/-- Last-interval Hom maps to Hom(x, y), compatible with union by each front interval. -/
structure Family {C : Carrier.{u}} (x y : C) (n : ℕ) where
  /-- For each front vertex i, a simplicial map from its last-interval path nerve to Hom(x, y).
  -/
  map (i : Fin (n + 1)) : nerve (LastPath.{u} i) ⟶ (x ⟶[SSet.{u}] y)
  /-- Union with a composable front-interval chain leaves the family value of the last factor
  unchanged in every simplicial degree. -/
  map_comp (i j : Fin (n + 1)) (q : SimplexCategoryᵒᵖ)
      (p : (nerve (SimplicialThickening.Path (ULift.up.{u} i.castSucc) (ULift.up.{u}
        j.castSucc))).obj q)
      (r : (nerve (LastPath.{u} j)).obj q) :
      (map i).app q (p.prod' r ⋙ SimplicialThickening.compFunctor
        (.mk (ULift.up i.castSucc)) (SimplicialThickening.mk (ULift.up j.castSucc))
        (SimplicialThickening.mk (ULift.up (Fin.last (n + 1))))) = (map j).app q r

variable {C : Carrier.{u}} {n : ℕ} (x y : C) (family : Family x y n)

/-- The vertex assignment x on the front ordinal and y on its last vertex. -/
abbrev object (a : Fin (n + 2)) : C := Fin.lastCases y (fun _ => x) a

/-- Every front vertex is assigned x. -/
theorem object_front (i : Fin (n + 1)) : object x y i.castSucc = x := Fin.lastCases_castSucc i

/-- The last vertex is assigned y. -/
theorem object_last : object x y (Fin.last (n + 1)) = y := Fin.lastCases_last

/-- The interval Hom map determined by the compatible last-interval family and enriched identities.
-/
def homMap (a b : Fin (n + 2)) :
    nerve (SimplicialThickening.Path (ULift.up.{u} a) (ULift.up.{u} b)) ⟶
      (object x y a ⟶[SSet.{u}] object x y b) := by
  classical
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last =>
      exact (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} y) ≫
        EnrichedHomEqualityTransport.hom (object_last x y).symm (object_last x y).symm
    | cast i =>
      exact HomUnitsAndEmpty.emptyMap
        (show ¬(ULift.up.{u} (Fin.last (n + 1)) : ULift.{u} (Fin (n + 2))) ≤ ULift.up
          i.castSucc from
          not_le.mpr (Fin.castSucc_lt_last i)) _
  | cast i =>
    cases b using Fin.lastCases with
    | last =>
      exact family.map i ≫
        EnrichedHomEqualityTransport.hom (object_front x y i).symm (object_last x y).symm
    | cast j =>
      exact (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x) ≫
        EnrichedHomEqualityTransport.hom (object_front x y i).symm (object_front x y j).symm

/-- After endpoint transport, a front-to-last Hom map is the corresponding family map. -/
theorem homMap_last (i : Fin (n + 1)) :
    homMap x y family i.castSucc (Fin.last (n + 1)) ≫
      eqToHom (congrArg₂ (fun a b : C => a ⟶[SSet.{u}] b) (object_front x y i)
        (object_last x y)) = family.map i := by
  simp only [homMap, EnrichedHomEqualityTransport.hom,
    Fin.lastCases_castSucc, Fin.lastCases_last,
    Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- After endpoint transport, a front-to-front Hom map factors through the enriched identity of x.
-/
theorem homMap_front (i j : Fin (n + 1)) :
    homMap x y family i.castSucc j.castSucc ≫
      eqToHom (congrArg₂ (fun a b : C => a ⟶[SSet.{u}] b) (object_front x y i)
        (object_front x y j)) =
      CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x := by
  simp only [homMap, EnrichedHomEqualityTransport.hom,
    Fin.lastCases_castSucc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

/-- The last-to-last Hom map factors through the enriched identity of y. -/
theorem homMap_last_last :
    homMap x y family (Fin.last (n + 1)) (Fin.last (n + 1)) ≫
      eqToHom (congrArg₂ (fun a b : C => a ⟶[SSet.{u}] b) (object_last x y) (object_last x y)) =
      CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} y := by
  simp only [homMap, EnrichedHomEqualityTransport.hom,
    Fin.lastCases_last, Category.assoc,
    eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- The family Hom maps preserve the enriched identity at every vertex. -/
theorem homMap_id (a : Fin (n + 2)) :
    eId SSet.{u} (SimplicialThickening.mk (ULift.up.{u} a)) ≫ homMap x y family a a =
      eId SSet.{u} (object x y a) := by
  cases a using Fin.lastCases with
  | last =>
    simp only [homMap, Fin.lastCases_last]
    apply EqualityTransport.identity_retarget (C := C) (A :=
      coherentSimplex.{u} ⦋n + 1⦌) (.mk (ULift.up.{u}
      (Fin.last (n + 1))) : coherentSimplex.{u} ⦋n + 1⦌)
      (object_last x y).symm
    ext q p
    rfl
  | cast i =>
    simp only [homMap, Fin.lastCases_castSucc]
    apply EqualityTransport.identity_retarget (C := C) (A :=
      coherentSimplex.{u} ⦋n + 1⦌) (.mk (ULift.up.{u}
      i.castSucc) : coherentSimplex.{u} ⦋n + 1⦌)
      (object_front x y i).symm
    ext q p
    rfl

/-- The family compatibility law makes the Hom maps preserve enriched composition. -/
theorem homMap_comp (a b c : Fin (n + 2)) :
    eComp SSet.{u} (SimplicialThickening.mk (ULift.up.{u} a))
      (SimplicialThickening.mk (ULift.up.{u} b)) (SimplicialThickening.mk (ULift.up.{u} c))
        ≫ homMap x y family a c =
      (homMap x y family a b ⊗ₘ homMap x y family b c) ≫
        eComp SSet.{u} (object x y a) (object x y b)
        (object x y c) := by
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last =>
      cases c using Fin.lastCases with
      | last =>
        simp only [homMap, Fin.lastCases_last]
        apply EqualityTransport.composition_retarget (C := C) (A := coherentSimplex.{u} ⦋n + 1⦌)
          (.mk (ULift.up.{u} (Fin.last (n + 1))) : coherentSimplex.{u} ⦋n + 1⦌)
          (SimplicialThickening.mk (ULift.up (Fin.last (n + 1)))) (SimplicialThickening.mk (ULift.up
            (Fin.last (n + 1))))
          (object_last x y).symm (object_last x y).symm (object_last x y).symm
        apply SSet.hom_ext
        intro q
        apply ConcreteCategory.hom_ext
        rintro ⟨p, r⟩
        change (eId SSet.{u} y).app q PUnit.unit =
          (eComp SSet.{u} y y y).app q ((eId SSet.{u} y).app q PUnit.unit,
            (eId SSet.{u} y).app q PUnit.unit)
        exact congr($(e_id_comp SSet.{u} y y).app q ((eId SSet.{u} y).app q PUnit.unit)).symm
      | cast k =>
        apply SSet.hom_ext
        intro q
        apply ConcreteCategory.hom_ext
        rintro ⟨p, r⟩
        exact False.elim ((not_le.mpr (Fin.castSucc_lt_last k))
          (show Fin.last (n + 1) ≤ k.castSucc from HomUnitsAndEmpty.source_order
            (a := ULift.up.{u} (Fin.last (n + 1))) (b := ULift.up.{u} k.castSucc) r))
    | cast j =>
      apply SSet.hom_ext
      intro q
      apply ConcreteCategory.hom_ext
      rintro ⟨p, r⟩
      exact False.elim ((not_le.mpr (Fin.castSucc_lt_last j))
        (show Fin.last (n + 1) ≤ j.castSucc from HomUnitsAndEmpty.source_order
          (a := ULift.up.{u} (Fin.last (n + 1))) (b := ULift.up.{u} j.castSucc) p))
  | cast i =>
    cases b using Fin.lastCases with
    | last =>
      cases c using Fin.lastCases with
      | last =>
        exact @SingletonHomUnits.right_comp (coherentSimplex.{u} ⦋n + 1⦌) C
          (.mk (ULift.up i.castSucc)) (.mk (ULift.up (Fin.last (n + 1))))
          (object x y i.castSucc) (object x y (Fin.last (n + 1)))
          (HomUnitsAndEmpty.unit_isIso (ULift.up.{u} (Fin.last (n + 1))))
          (homMap x y family (Fin.last (n + 1)) (Fin.last (n + 1)))
          (homMap x y family i.castSucc (Fin.last (n + 1))) (homMap_id x y family (Fin.last
            (n + 1)))
      | cast k =>
        apply SSet.hom_ext
        intro q
        apply ConcreteCategory.hom_ext
        rintro ⟨p, r⟩
        exact False.elim ((not_le.mpr (Fin.castSucc_lt_last k))
          (show Fin.last (n + 1) ≤ k.castSucc from HomUnitsAndEmpty.source_order
            (a := ULift.up.{u} (Fin.last (n + 1))) (b := ULift.up.{u} k.castSucc) r))
    | cast j =>
      cases c using Fin.lastCases with
      | last =>
        simp only [homMap, Fin.lastCases_castSucc, Fin.lastCases_last]
        apply EqualityTransport.composition_retarget (C := C) (A := coherentSimplex.{u} ⦋n + 1⦌)
          (.mk (ULift.up.{u} i.castSucc) : coherentSimplex.{u} ⦋n + 1⦌)
          (SimplicialThickening.mk (ULift.up j.castSucc)) (SimplicialThickening.mk (ULift.up
            (Fin.last (n + 1))))
          (object_front x y i).symm (object_front x y j).symm (object_last x y).symm
        apply SSet.hom_ext
        intro q
        apply ConcreteCategory.hom_ext
        rintro ⟨p, r⟩
        change (family.map i).app q (p.prod' r ⋙ SimplicialThickening.compFunctor _ _ _) =
          (eComp SSet.{u} x x y).app q ((eId SSet.{u} x).app q PUnit.unit, (family.map j).app q r)
        have h := family.map_comp i j q p r
        exact h.trans (congr($(e_id_comp SSet.{u} x y).app q ((family.map j).app q r))).symm
      | cast k =>
        simp only [homMap, Fin.lastCases_castSucc]
        apply EqualityTransport.composition_retarget (C := C) (A := coherentSimplex.{u} ⦋n + 1⦌)
          (.mk (ULift.up.{u} i.castSucc) : coherentSimplex.{u} ⦋n + 1⦌)
          (SimplicialThickening.mk (ULift.up j.castSucc)) (SimplicialThickening.mk (ULift.up
            k.castSucc))
          (object_front x y i).symm (object_front x y j).symm (object_front x y k).symm
        apply SSet.hom_ext
        intro q
        apply ConcreteCategory.hom_ext
        rintro ⟨p, r⟩
        change (eId SSet.{u} x).app q PUnit.unit =
          (eComp SSet.{u} x x x).app q ((eId SSet.{u} x).app q PUnit.unit,
            (eId SSet.{u} x).app q PUnit.unit)
        exact congr($(e_id_comp SSet.{u} x x).app q ((eId SSet.{u} x).app q PUnit.unit)).symm

/-- The coherent (n+1)-simplex defined by the compatible family. -/
def simplex : coherentSimplex.{u} ⦋n + 1⦌ ⟶ C where
  obj a := object x y a.as.down
  map a b := homMap x y family a.as.down b.as.down
  map_id a := homMap_id x y family a.as.down
  map_comp a b c := homMap_comp x y family a.as.down b.as.down c.as.down

/-- The family simplex sends every front vertex to x. -/
theorem simplex_front (i : Fin (n + 1)) : (simplex x y family).obj (.mk (ULift.up
  i.castSucc)) = x := by
  simp only [simplex, object_front]

/-- The family simplex sends its last vertex to y. -/
theorem simplex_last : (simplex x y family).obj (.mk (ULift.up (Fin.last (n + 1)))) = y := by
  simp only [simplex, object_last]

end CategoryTheory.CoherentRealization.HomFrontFamily
