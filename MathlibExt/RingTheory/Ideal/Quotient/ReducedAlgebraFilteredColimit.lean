/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebra

/-!
# Filtered colimits and nilradical reduction

Filtered colimits of reduced commutative algebras are reduced. If a power of an element
represented at one stage vanishes in the colimit, the same power vanishes at a later stage.
Consequently the ambient colimit of the diagram of reductions already lies in reduced
algebras, and is identified by the reflector with the reduction of the original colimit.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CommAlgCat

universe u

variable {R : Type u} [CommRing R] {J : Type u} [Category.{u} J] [IsFiltered J]
variable (F : J ⥤ CommAlgCat.{u} R)

private theorem forget_preserves_filtered_shape :
    PreservesColimitsOfShape J (forget (CommAlgCat.{u} R)) := by
  change PreservesColimitsOfShape J
    (((commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙ Under.forget _) ⋙ forget CommRingCat)
  infer_instance

/-- An element in the chosen filtered colimit of commutative algebras is represented at a stage. -/
theorem filteredColimit_exists_rep (x : (colimit F : CommAlgCat R)) :
    ∃ (j : J) (a : F.obj j), colimit.ι F j a = x := by
  let := forget_preserves_filtered_shape (R := R) (J := J)
  exact Concrete.colimit_exists_rep F x

/-- A power vanishes in the filtered colimit if and only if that power is zero at a
later stage along a single transition from the given stage. -/
theorem filteredColimit_ι_pow_eq_zero_iff (j : J) (a : F.obj j) (n : ℕ) :
    (colimit.ι F j a) ^ n = 0 ↔ ∃ (k : J) (f : j ⟶ k), (F.map f a) ^ n = 0 := by
  let := forget_preserves_filtered_shape (R := R) (J := J)
  have h := (colimit.isColimit F).eq_iff' (a ^ n) (0 : F.obj j)
  change (colimit.ι F j).hom (a ^ n) = (colimit.ι F j).hom 0 ↔
    ∃ (k : J) (f : j ⟶ k), (F.map f).hom (a ^ n) = (F.map f).hom 0 at h
  simpa only [map_pow, map_zero] using h

/-- The filtered colimit of a diagram of reduced commutative algebras is reduced. -/
theorem isReduced_filteredColimit (hF : ∀ j, IsReduced (F.obj j)) :
    IsReduced (colimit F : CommAlgCat R) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨j, a, rfl⟩ := filteredColimit_exists_rep F x
  obtain ⟨n, hn⟩ := hx
  obtain ⟨k, f, hf⟩ := (filteredColimit_ι_pow_eq_zero_iff F j a n).1 hn
  let := hF k
  have hz : F.map f a = 0 := IsReduced.eq_zero _ ⟨n, hf⟩
  have h := congrArg (fun k : F.obj j ⟶ colimit F ↦ k a) (colimit.w F f)
  rw [CommAlgCat.comp_apply, hz] at h
  exact h.symm.trans (map_zero (colimit.ι F k).hom)

local notation "Red" => reductionFunctor R
local notation "Reflector" => reductionReflector R
local notation "Inclusion" => reducedInclusion R

/-- The ambient filtered colimit of the reduced stages, viewed as a cocone in reduced
algebras, with the original ambient colimit injections. -/
def filteredColimitReducedCocone : Cocone (F ⋙ Reflector) where
  pt := ⟨colimit (F ⋙ Red), isReduced_filteredColimit (F ⋙ Red) fun j ↦
    isReduced_reduction (F.obj j)⟩
  ι :=
    { app j := ObjectProperty.homMk (colimit.ι (F ⋙ Red) j)
      naturality i j f := by
        apply ObjectProperty.hom_ext
        change (F ⋙ Red).map f ≫ colimit.ι (F ⋙ Red) j =
          colimit.ι (F ⋙ Red) i ≫ 𝟙 _
        rw [Category.comp_id, colimit.w] }

/-- The cocone of the ambient filtered colimit is colimiting in reduced algebras. -/
def filteredColimitReducedCoconeIsColimit : IsColimit (filteredColimitReducedCocone F) :=
  isColimitOfReflects (reducedInclusion R) (colimit.isColimit (F ⋙ Red))

/-- Reflecting the original colimit cocone gives a colimit in reduced algebras. -/
def reductionReflectorFilteredColimitIsColimit :
    IsColimit ((Reflector).mapCocone (colimit.cocone F)) := by
  letI := (reductionAdjunction R).isLeftAdjoint
  exact isColimitOfPreserves (reductionReflector R) (colimit.isColimit F)

/-- The reduction of the filtered colimit is canonically isomorphic to the ambient filtered
colimit of the reduced stages. -/
def reductionFilteredColimitIso : (Red).obj (colimit F) ≅ colimit (F ⋙ Red) :=
  (Inclusion).mapIso ((reductionReflectorFilteredColimitIsColimit F).coconePointUniqueUpToIso
    (filteredColimitReducedCoconeIsColimit F))

/-- The forward comparison sends the reduction of each injection to the injection from the
corresponding reduced stage. -/
@[reassoc (attr := simp)]
theorem reductionFilteredColimitIso_hom_ι (j : J) :
    (Red).map (colimit.ι F j) ≫ (reductionFilteredColimitIso F).hom = colimit.ι (F ⋙ Red) j :=
  congrArg (Inclusion).map
    (IsColimit.comp_coconePointUniqueUpToIso_hom (reductionReflectorFilteredColimitIsColimit F)
      (filteredColimitReducedCoconeIsColimit F) j)

/-- The inverse comparison restricts to the reduction of the original injection at each stage. -/
@[reassoc (attr := simp)]
theorem reductionFilteredColimitIso_inv_ι (j : J) :
    colimit.ι (F ⋙ Red) j ≫ (reductionFilteredColimitIso F).inv = (Red).map (colimit.ι F j) :=
  congrArg (Inclusion).map
    (IsColimit.comp_coconePointUniqueUpToIso_inv (reductionReflectorFilteredColimitIsColimit F)
      (filteredColimitReducedCoconeIsColimit F) j)

/-- On a representative from a stage, reducing after inclusion and including after reduction
agree under the canonical comparison. -/
@[simp]
theorem reductionFilteredColimitIso_hom_mk (j : J) (a : F.obj j) :
    (reductionFilteredColimitIso F).hom
        (Ideal.Quotient.mk (nilradical (colimit F : CommAlgCat R)) (colimit.ι F j a)) =
      colimit.ι (F ⋙ Red) j (Ideal.Quotient.mk (nilradical (F.obj j)) a) :=
  congrArg (fun m : (Red).obj (F.obj j) ⟶ colimit (F ⋙ Red) ↦
    m (Ideal.Quotient.mk (nilradical (F.obj j)) a)) (reductionFilteredColimitIso_hom_ι F j)

/-- The inverse sends a stage's residue class to the class of its image in the original colimit. -/
@[simp]
theorem reductionFilteredColimitIso_inv_mk (j : J) (a : F.obj j) :
    (reductionFilteredColimitIso F).inv
        (colimit.ι (F ⋙ Red) j (Ideal.Quotient.mk (nilradical (F.obj j)) a)) =
      Ideal.Quotient.mk (nilradical (colimit F : CommAlgCat R)) (colimit.ι F j a) :=
  congrArg (fun m : (Red).obj (F.obj j) ⟶ (Red).obj (colimit F) ↦
    m (Ideal.Quotient.mk (nilradical (F.obj j)) a)) (reductionFilteredColimitIso_inv_ι F j)

end CommAlgCat
