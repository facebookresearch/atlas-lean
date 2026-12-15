/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovFilteredCoefficient
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Tactic

/-!
# Exhaustion of the original right-derived truncation-image filtration

The original image inclusions form a colimiting cocone with target
`Hⁿ(R⁺F(X))`. The proof uses the earned full level at `q=n+1` and compares
every other cutoff with their maximum. It constructs the universal
descent directly, so no countable-colimit existence or preservation
hypothesis is needed.

The universal coefficient map is the original derived-homology map.
This describes a colimit of the actual image filtration of a fixed
homology target; it does not exchange homology with a limit or colimit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The cocone consists of the original image inclusions into the
original right-derived homology target. -/
def nativeRightDerivedPostnikovFiltrationCocone
    (X : DerivedCategory.Plus C) (n : ℤ) :
    Cocone (nativeRightDerivedPostnikovFilteredObject F X n).filtration.diagram where
  pt := (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj X)
  ι := (nativeRightDerivedPostnikovFilteredObject F X n).filtration.ι

/-- The actual full level at n+1 earns a colimiting cocone of the
entire original integer-indexed image filtration. -/
def nativeRightDerivedPostnikovFiltrationIsColimit
    (X : DerivedCategory.Plus C) (n : ℤ) :
    IsColimit (nativeRightDerivedPostnikovFiltrationCocone F X n) := by
  let A := nativeRightDerivedPostnikovFilteredObject F X n
  let q₀ : ℤ := n+1
  let e₀ := nativeRightDerivedPostnikovFilteredObjectFullIso F X n q₀ (by omega)
  refine
    { desc := fun c => e₀.inv ≫ c.ι.app q₀
      fac := ?_
      uniq := ?_ }
  · intro c q
    let j := max q q₀
    let u : q ⟶ j := homOfLE (le_max_left q q₀)
    let v : q₀ ⟶ j := homOfLE (le_max_right q q₀)
    have hnj : n < j := lt_of_lt_of_le (by dsimp [q₀]; omega) (le_max_right q q₀)
    let e := nativeRightDerivedPostnikovFilteredObjectFullIso F X n j hnj
    have hu : A.filtration.diagram.map u ≫ e.hom = A.filtration.ι.app q := by
      simpa only [Functor.const_map, Category.comp_id] using A.filtration.ι.naturality u
    have hv : A.filtration.diagram.map v ≫ e.hom = e₀.hom := by
      simpa only [Functor.const_map, Category.comp_id] using A.filtration.ι.naturality v
    have hq : A.filtration.ι.app q ≫ e.inv = A.filtration.diagram.map u := by
      apply (cancel_mono e.hom).1
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hu]
    have hq₀ : e₀.inv ≫ A.filtration.diagram.map v = e.inv := by
      apply (cancel_mono e.hom).1
      simp only [Category.assoc, hv, Iso.inv_hom_id]
    change A.filtration.ι.app q ≫ (e₀.inv ≫ c.ι.app q₀) = c.ι.app q
    calc
      A.filtration.ι.app q ≫ (e₀.inv ≫ c.ι.app q₀) =
        A.filtration.ι.app q ≫ (e₀.inv ≫ A.filtration.diagram.map v) ≫ c.ι.app j := by
          rw [← c.w v]
          simp only [Category.assoc]
      _ = A.filtration.ι.app q ≫ e.inv ≫ c.ι.app j := by rw [hq₀]
      _ = A.filtration.diagram.map u ≫ c.ι.app j := by rw [← Category.assoc, hq]
      _ = c.ι.app q := c.w u
  · intro c m hm
    apply (cancel_epi e₀.hom).1
    change e₀.hom ≫ m = e₀.hom ≫ (e₀.inv ≫ c.ι.app q₀)
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact hm q₀

/-- The original filtration has a colimit by the constructed universal
cocone, even without a global colimit-existence assumption on D. -/
theorem nativeRightDerivedPostnikovFiltration_hasColimit
    (X : DerivedCategory.Plus C) (n : ℤ) :
    HasColimit (nativeRightDerivedPostnikovFilteredObject F X n).filtration.diagram :=
  ⟨⟨nativeRightDerivedPostnikovFiltrationCocone F X n,
    nativeRightDerivedPostnikovFiltrationIsColimit F X n⟩⟩

variable {F} {G : C ⥤ D} [G.Additive] (α : F ⟶ G)

/-- The original filtered coefficient map followed by the target's
original image inclusions is a cocone on the source filtration. -/
def nativeRightDerivedPostnikovFiltrationCoefficientCocone
    (X : DerivedCategory.Plus C) (n : ℤ) :
    Cocone (nativeRightDerivedPostnikovFilteredObject F X n).filtration.diagram where
  pt := (DerivedCategory.Plus.homologyFunctor D n).obj (G.rightDerivedFunctorPlus.obj X)
  ι := (nativeRightDerivedPostnikovFilteredCoefficient α X n).natTrans ≫
    (nativeRightDerivedPostnikovFilteredObject G X n).filtration.ι

/-- The universal map of the actual image-filtration colimit is the
original derived-homology coefficient map. -/
theorem nativeRightDerivedPostnikovFiltration_desc_coefficient
    (X : DerivedCategory.Plus C) (n : ℤ) :
    (nativeRightDerivedPostnikovFiltrationIsColimit F X n).desc
        (nativeRightDerivedPostnikovFiltrationCoefficientCocone α X n) =
      (DerivedCategory.Plus.homologyFunctor D n).map (α.rightDerivedFunctorPlus.app X) := by
  apply (nativeRightDerivedPostnikovFiltrationIsColimit F X n).hom_ext
  intro q
  rw [(nativeRightDerivedPostnikovFiltrationIsColimit F X n).fac]
  exact (nativeRightDerivedPostnikovFilteredCoefficient α X n).comm q

/-- Original input maps also induce their original derived-homology
map on the actual image-filtration colimit. -/
theorem nativeRightDerivedPostnikovFiltration_desc_input
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (n : ℤ) :
    (nativeRightDerivedPostnikovFiltrationIsColimit F X n).desc
        (Cocone.mk ((DerivedCategory.Plus.homologyFunctor D n).obj
          (F.rightDerivedFunctorPlus.obj Y))
          ((nativeRightDerivedPostnikovFilteredMap F f n).natTrans ≫
            (nativeRightDerivedPostnikovFilteredObject F Y n).filtration.ι)) =
      (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) := by
  apply (nativeRightDerivedPostnikovFiltrationIsColimit F X n).hom_ext
  intro q
  rw [(nativeRightDerivedPostnikovFiltrationIsColimit F X n).fac]
  exact (nativeRightDerivedPostnikovFilteredMap F f n).comm q

end CategoryTheory.Functor
