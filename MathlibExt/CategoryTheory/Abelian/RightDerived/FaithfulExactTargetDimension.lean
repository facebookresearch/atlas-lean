/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.FaithfulPostcomposition
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ResolutionComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactVanishing

/-!
# Cohomological dimension detected by an exact faithful target functor

For additive `F : C ⥤ D` and an exact additive `G : D ⥤ E` between abelian
categories, the canonical comparison identifies `Rⁿ(F ⋙ G)(X)` with `G(RⁿF(X))`.
If `G` is faithful, it therefore detects vanishing, support, and cohomological
dimension of the ordinary right-derived functors of `F`.

The comparison also carries the degree-zero unit of `F ⋙ G` to the image under `G`
of the degree-zero unit of `F`. This follows from the augmentation of the same
injective resolution and the canonical projections from cycles to cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The forward canonical postcomposition comparison in degree zero carries the
unit of `F ⋙ G` to `G` applied to the unit of `F`, at every object. -/
@[reassoc]
theorem toRightDerivedZero_comp_rightDerivedCompIso_hom_app (X : C) :
    (F ⋙ G).toRightDerivedZero.app X ≫ (F.rightDerivedCompIso G 0).hom.app X =
      G.map (F.toRightDerivedZero.app X) := by
  let I := injectiveResolution X
  let K := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let B := (K.sc 0).mapHomologyIso G
  have hcycles : I.toRightDerivedZero' (F ⋙ G) ≫ ((K.sc 0).mapCyclesIso G).hom =
      G.map (I.toRightDerivedZero' F) := by
    apply (cancel_mono (G.map (K.iCycles 0))).mp
    change (I.toRightDerivedZero' (F ⋙ G) ≫ ((K.sc 0).mapCyclesIso G).hom) ≫
        G.map (K.sc 0).iCycles = G.map (I.toRightDerivedZero' F) ≫ G.map (K.sc 0).iCycles
    calc
      (I.toRightDerivedZero' (F ⋙ G) ≫ ((K.sc 0).mapCyclesIso G).hom) ≫
          G.map (K.sc 0).iCycles =
        I.toRightDerivedZero' (F ⋙ G) ≫ ((K.sc 0).map G).iCycles := by
        rw [Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles]
      _ = (F ⋙ G).map (I.ι.f 0) := by
        simpa only [K, HomologicalComplex.iCycles, HomologicalComplex.sc,
          HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor',
          Functor.mapHomologicalComplex, ShortComplex.map, Functor.comp_obj,
          Functor.comp_map] using I.toRightDerivedZero'_comp_iCycles (F ⋙ G)
      _ = G.map (F.map (I.ι.f 0)) := rfl
      _ = G.map (I.toRightDerivedZero' F ≫ K.iCycles 0) :=
        congrArg (fun f => G.map f) (I.toRightDerivedZero'_comp_iCycles F).symm
      _ = G.map (I.toRightDerivedZero' F) ≫ G.map (K.iCycles 0) := G.map_comp _ _
  have hclass : I.toRightDerivedZero' (F ⋙ G) ≫
      (((F ⋙ G).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homologyπ 0 ≫ B.hom =
        G.map (I.toRightDerivedZero' F ≫ K.homologyπ 0) := by
    change I.toRightDerivedZero' (F ⋙ G) ≫ ((K.sc 0).map G).homologyπ ≫
      ((K.sc 0).mapHomologyIso G).hom = _
    rw [ShortComplex.homologyπ_comp_mapHomologyIso_hom,
      ← Category.assoc, hcycles, ← G.map_comp]
    rfl
  rw [I.toRightDerivedZero_eq (F ⋙ G), rightDerivedCompIso_hom_app F G 0 X,
    I.toRightDerivedZero_eq F]
  dsimp only [HomologicalComplex.mapHomologyFunctorIso, NatIso.ofComponents]
  simp only [CochainComplex.isoHomologyπ₀, HomologicalComplex.isoHomologyπ_hom,
    Category.assoc]
  change I.toRightDerivedZero' (F ⋙ G) ≫
      (((F ⋙ G).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homologyπ 0 ≫
        (I.isoRightDerivedObj (F ⋙ G) 0).inv ≫
          ((I.isoRightDerivedObj (F ⋙ G) 0).hom ≫ B.hom ≫
            G.map (I.isoRightDerivedObj F 0).inv) =
      G.map (I.toRightDerivedZero' F ≫ K.homologyπ 0 ≫ (I.isoRightDerivedObj F 0).inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  simpa only [Category.assoc, Functor.map_comp] using
    congrArg (fun f => f ≫ G.map (I.isoRightDerivedObj F 0).inv) hclass

/-- The canonical comparison in degree zero preserves the original units as an
equality of natural transformations. -/
@[reassoc]
theorem toRightDerivedZero_comp_rightDerivedCompIso_hom :
    (F ⋙ G).toRightDerivedZero ≫ (F.rightDerivedCompIso G 0).hom =
      whiskerRight F.toRightDerivedZero G := by
  ext X
  exact toRightDerivedZero_comp_rightDerivedCompIso_hom_app F G X

/-- An upper bound for the right-derived functors of `F` remains an upper bound
after postcomposition with the exact additive functor `G`. -/
theorem rightDerived_vanishesAbove_postcomposition (d : ℕ)
    (h : FunctorFamily.VanishesAbove F.rightDerived d) :
    FunctorFamily.VanishesAbove (F ⋙ G).rightDerived d :=
  (FunctorFamily.vanishesAbove_natIso_iff (fun n => F.rightDerivedCompIso G n) d).mpr
    (h.comp G)

variable [G.Faithful]

/-- An exact faithful target functor detects vanishing of each ordinary
right-derived object through the canonical postcomposition comparison. -/
theorem rightDerived_isZero_obj_postcomposition_iff (n : ℕ) (X : C) :
    IsZero (((F ⋙ G).rightDerived n).obj X) ↔ IsZero ((F.rightDerived n).obj X) :=
  ((F.rightDerivedCompIso G n).app X).isZero_iff.trans
    (G.isZero_obj_iff_of_faithful ((F.rightDerived n).obj X))

/-- An exact faithful target functor detects every upper bound on the derived
cohomology of one fixed object. -/
theorem rightDerived_vanishesAbove_obj_postcomposition_iff (X : C) (d : ℕ) :
    (∀ n : ℕ, d < n → IsZero (((F ⋙ G).rightDerived n).obj X)) ↔
      ∀ n : ℕ, d < n → IsZero ((F.rightDerived n).obj X) := by
  constructor <;> intro h n hn
  · exact (rightDerived_isZero_obj_postcomposition_iff F G n X).mp (h n hn)
  · exact (rightDerived_isZero_obj_postcomposition_iff F G n X).mpr (h n hn)

/-- Exact faithful postcomposition preserves the degrees in which some object
has nonzero ordinary right-derived cohomology. -/
theorem rightDerived_support_postcomposition :
    FunctorFamily.support (F ⋙ G).rightDerived = FunctorFamily.support F.rightDerived :=
  (FunctorFamily.support_natIso (fun n => F.rightDerivedCompIso G n)).trans
    (FunctorFamily.support_comp F.rightDerived G)

/-- Exact faithful postcomposition preserves and reflects the vanishing of the
entire ordinary right-derived family. -/
theorem rightDerived_isZeroFamily_postcomposition_iff :
    FunctorFamily.IsZeroFamily (F ⋙ G).rightDerived ↔
      FunctorFamily.IsZeroFamily F.rightDerived :=
  (FunctorFamily.isZeroFamily_natIso_iff (fun n => F.rightDerivedCompIso G n)).trans
    (FunctorFamily.isZeroFamily_comp_iff F.rightDerived G)

/-- Exact faithful postcomposition preserves and reflects every uniform
cohomological upper bound. -/
theorem rightDerived_vanishesAbove_postcomposition_iff (d : ℕ) :
    FunctorFamily.VanishesAbove (F ⋙ G).rightDerived d ↔
      FunctorFamily.VanishesAbove F.rightDerived d :=
  (FunctorFamily.vanishesAbove_natIso_iff (fun n => F.rightDerivedCompIso G n) d).trans
    (FunctorFamily.vanishesAbove_comp_iff F.rightDerived G d)

/-- An exact faithful target functor preserves the top nonzero degree and all
higher vanishing, hence preserves cohomological dimension. -/
theorem rightDerived_hasDimension_postcomposition_iff (d : ℕ) :
    FunctorFamily.HasDimension (F ⋙ G).rightDerived d ↔
      FunctorFamily.HasDimension F.rightDerived d :=
  (FunctorFamily.hasDimension_natIso_iff (fun n => F.rightDerivedCompIso G n) d).trans
    (FunctorFamily.hasDimension_comp_iff F.rightDerived G d)

/-- Finiteness of a uniform cohomological upper bound can be tested after exact
faithful postcomposition. -/
theorem rightDerived_hasFiniteUpperBound_postcomposition_iff :
    (∃ d : ℕ, FunctorFamily.VanishesAbove (F ⋙ G).rightDerived d) ↔
      ∃ d : ℕ, FunctorFamily.VanishesAbove F.rightDerived d := by
  constructor <;> rintro ⟨d, hd⟩
  · exact ⟨d, (rightDerived_vanishesAbove_postcomposition_iff F G d).mp hd⟩
  · exact ⟨d, (rightDerived_vanishesAbove_postcomposition_iff F G d).mpr hd⟩

/-- If `C` has enough injectives and `F ⋙ G` preserves finite limits and finite
colimits, exact faithful postcomposition detects the zero upper bound for `F`. -/
theorem rightDerived_vanishesAbove_zero_of_exact_postcomposition [EnoughInjectives C]
    [PreservesFiniteLimits (F ⋙ G)] [PreservesFiniteColimits (F ⋙ G)] :
    FunctorFamily.VanishesAbove F.rightDerived 0 :=
  (rightDerived_vanishesAbove_postcomposition_iff F G 0).mp
    (F ⋙ G).rightDerived_vanishesAbove_zero_of_exact

end CategoryTheory.Functor
