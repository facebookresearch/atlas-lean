/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Exhaustive filtered colimits of modules and complexes

A cocone of modules is colimiting when its legs are monomorphisms and every
element of its vertex lies in one leg. The proof uses the native filtered
colimit: two representatives with the same image become equal at a common
later object, where the cocone leg is injective.

Applying this criterion in each degree gives the corresponding result for
homological complexes of modules. All comparison maps are the original
cocone legs and the native colimit descent map.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u v w

namespace ModuleCat

variable {R : Type u} [Ring R]
variable {J : Type v} [SmallCategory J] [IsFiltered J]

/-- The native filtered-colimit descent map reads a representative through
the original cocone leg. -/
theorem filteredCoconeDesc_mk
    (F : J ⥤ ModuleCat.{max v u, u} R) (s : Cocone F)
    (j : J) (x : F.obj j) :
    FilteredColimits.colimitDesc F s (FilteredColimits.M.mk F ⟨j, x⟩) =
      s.ι.app j x := by
  exact ConcreteCategory.congr_hom (FilteredColimits.ι_colimitDesc F s j) x

/-- Monic legs make the native filtered-colimit descent map injective. -/
theorem filteredCoconeDesc_injective_of_mono
    (F : J ⥤ ModuleCat.{max v u, u} R) (s : Cocone F)
    (hmono : ∀ j, Mono (s.ι.app j)) :
    Function.Injective (FilteredColimits.colimitDesc F s) := by
  intro x y hxy
  obtain ⟨j, a, rfl⟩ := FilteredColimits.M.mk_surjective F x
  obtain ⟨k, b, rfl⟩ := FilteredColimits.M.mk_surjective F y
  rw [filteredCoconeDesc_mk, filteredCoconeDesc_mk] at hxy
  let l := IsFiltered.max j k
  let f : j ⟶ l := IsFiltered.leftToMax j k
  let g : k ⟶ l := IsFiltered.rightToMax j k
  have hj : s.ι.app l (F.map f a) = s.ι.app j a := by
    simpa using ConcreteCategory.congr_hom (s.ι.naturality f) a
  have hk : s.ι.app l (F.map g b) = s.ι.app k b := by
    simpa using ConcreteCategory.congr_hom (s.ι.naturality g) b
  have hab : F.map f a = F.map g b :=
    (mono_iff_injective (s.ι.app l)).mp (hmono l) (hj.trans (hxy.trans hk.symm))
  exact FilteredColimits.M.mk_eq F ⟨j, a⟩ ⟨k, b⟩ ⟨l, f, g, hab⟩

/-- Elementwise exhaustion makes the native filtered-colimit descent map
surjective. -/
theorem filteredCoconeDesc_surjective_of_exhaustive
    (F : J ⥤ ModuleCat.{max v u, u} R) (s : Cocone F)
    (hexhaustive : ∀ x : s.pt, ∃ j, ∃ y : F.obj j, s.ι.app j y = x) :
    Function.Surjective (FilteredColimits.colimitDesc F s) := by
  intro x
  obtain ⟨j, y, hy⟩ := hexhaustive x
  exact ⟨FilteredColimits.M.mk F ⟨j, y⟩, (filteredCoconeDesc_mk F s j y).trans hy⟩

/-- The native filtered-colimit module is the vertex of an exhaustive
cocone with monic legs. -/
def filteredCoconePointIsoOfMonoExhaustive
    (F : J ⥤ ModuleCat.{max v u, u} R) (s : Cocone F)
    (hmono : ∀ j, Mono (s.ι.app j))
    (hexhaustive : ∀ x : s.pt, ∃ j, ∃ y : F.obj j, s.ι.app j y = x) :
    FilteredColimits.colimit F ≅ s.pt :=
  (LinearEquiv.ofBijective (FilteredColimits.colimitDesc F s).hom
    ⟨filteredCoconeDesc_injective_of_mono F s hmono,
      filteredCoconeDesc_surjective_of_exhaustive F s hexhaustive⟩).toModuleIso

/-- The point comparison is the native descent map. -/
@[simp]
theorem filteredCoconePointIsoOfMonoExhaustive_hom
    (F : J ⥤ ModuleCat.{max v u, u} R) (s : Cocone F)
    (hmono : ∀ j, Mono (s.ι.app j))
    (hexhaustive : ∀ x : s.pt, ∃ j, ∃ y : F.obj j, s.ι.app j y = x) :
    (filteredCoconePointIsoOfMonoExhaustive F s hmono hexhaustive).hom =
      FilteredColimits.colimitDesc F s := rfl

/-- An exhaustive cocone of modules with monic legs is a colimit cocone. -/
def filteredCoconeIsColimitOfMonoExhaustive
    (F : J ⥤ ModuleCat.{max v u, u} R) (s : Cocone F)
    (hmono : ∀ j, Mono (s.ι.app j))
    (hexhaustive : ∀ x : s.pt, ∃ j, ∃ y : F.obj j, s.ι.app j y = x) :
    IsColimit s := by
  haveI : IsIso (FilteredColimits.colimitDesc F s) := by
    change IsIso (filteredCoconePointIsoOfMonoExhaustive F s hmono hexhaustive).hom
    infer_instance
  exact (FilteredColimits.colimitCoconeIsColimit F).ofPointIso

end ModuleCat

namespace HomologicalComplex

variable {R : Type u} [Ring R]
variable {J : Type v} [SmallCategory J] [IsFiltered J]
variable {ι : Type w} (c : ComplexShape ι)

/-- A filtered cocone of complexes is colimiting if its original legs are
monic and exhaustive in every degree. -/
def filteredCoconeIsColimitOfDegreewiseMonoExhaustive
    (F : J ⥤ HomologicalComplex (ModuleCat.{max v u, u} R) c) (s : Cocone F)
    (hmono : ∀ j i, Mono ((s.ι.app j).f i))
    (hexhaustive : ∀ i (x : s.pt.X i),
      ∃ j, ∃ y : (F.obj j).X i, (s.ι.app j).f i y = x) :
    IsColimit s := by
  apply isColimitOfEval F s
  intro i
  exact ModuleCat.filteredCoconeIsColimitOfMonoExhaustive
    (F ⋙ eval (ModuleCat R) c i) ((eval (ModuleCat R) c i).mapCocone s)
    (fun j => hmono j i) (hexhaustive i)

end HomologicalComplex
