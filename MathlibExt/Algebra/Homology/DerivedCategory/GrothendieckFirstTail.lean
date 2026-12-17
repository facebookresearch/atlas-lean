/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedLowestHomology
public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckPageTwoEdge
import Mathlib.Tactic

/-!
# The first higher-truncation term and the injective edge

The first homology of the right-derived higher truncation is `G(H¹ A)` for
an additive left-exact `G`. Its degree-zero homology vanishes, so the first
truncation edge map is a monomorphism. On the original mapped resolution,
the higher-truncation term is therefore `G(R¹F X)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Functor

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

/-- The first higher-truncation term is the image under `G` of the original first homology. -/
def grothendieckEdgeTailFirstIso (A : DerivedCategory.Plus D) :
    grothendieckEdgeTail G A 1 ≅
      G.obj ((DerivedCategory.Plus.homologyFunctor D 1).obj A) :=
  grothendieckEdgeTailIso G A 1 ≪≫
    rightDerivedLowestHomologyIso G
      (((DerivedCategory.Plus.TStructure.t (C := D)).truncGE 1).obj A) 1 ≪≫
    G.mapIso (((DerivedCategory.Plus.homologyTruncGEIso (D := D) 1).app A).symm)

/-- The first-tail comparison preserves arbitrary maps of the original bounded-below objects. -/
theorem grothendieckEdgeTailFirstIso_hom_naturality
    {A B : DerivedCategory.Plus D} (f : A ⟶ B) :
    (((grothendieckSpectralObjectFunctor G).map f).hom 1).app
        (mk₁ (homOfLE (show ((1 : ℤ) : EInt) ≤ ⊤ from le_top))) ≫
        (grothendieckEdgeTailFirstIso G B).hom =
      (grothendieckEdgeTailFirstIso G A).hom ≫
        G.map ((DerivedCategory.Plus.homologyFunctor D 1).map f) := by
  let t := DerivedCategory.Plus.TStructure.t (C := D)
  let J := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor E 1
  let eA := rightDerivedLowestHomologyIso G ((t.truncGE 1).obj A) 1
  let eB := rightDerivedLowestHomologyIso G ((t.truncGE 1).obj B) 1
  let pA := (DerivedCategory.Plus.homologyTruncGEIso (D := D) 1).inv.app A
  let pB := (DerivedCategory.Plus.homologyTruncGEIso (D := D) 1).inv.app B
  have h := rightDerivedLowestHomologyIso_hom_naturality G ((t.truncGE 1).map f) 1
  have hp := congrArg G.map
    ((DerivedCategory.Plus.homologyTruncGEIso (D := D) 1).inv.naturality f)
  simp only [Functor.map_comp, Functor.comp_map] at hp
  simp only [grothendieckEdgeTailFirstIso, grothendieckEdgeTailIso,
    grothendieckSpectralObjectIntervalIso, Iso.trans_hom, Iso.refl_hom,
    Category.id_comp, Functor.mapIso_hom, Category.assoc]
  change J.map ((t.truncGE 1).map f) ≫ eB.hom ≫ G.map pB =
    eA.hom ≫ G.map pA ≫ G.map ((DerivedCategory.Plus.homologyFunctor D 1).map f)
  calc
    _ = eA.hom ≫
        G.map ((DerivedCategory.Plus.homologyFunctor D 1).map ((t.truncGE 1).map f)) ≫
        G.map pB := by
      simpa only [Category.assoc] using congrArg (fun k => k ≫ G.map pB) h
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun k => eA.hom ≫ k) hp

/-- The higher-truncation term has zero degree-zero homology after right derivation. -/
theorem isZero_grothendieckEdgeTail_zero (A : DerivedCategory.Plus D) :
    IsZero (grothendieckEdgeTail G A 0) := by
  change IsZero ((DerivedCategory.Plus.homologyFunctor E 0).obj
    (G.rightDerivedFunctorPlus.obj
      (((DerivedCategory.Plus.TStructure.t (C := D)).truncGE 1).obj A)))
  exact G.isZero_rightDerivedFunctorPlus_homology_of_lt _ 1 0 (by omega)

/-- The first edge from the ordinary bottom row to total hyperderived homology is injective. -/
theorem mono_grothendieckEdge_one (A : DerivedCategory.Plus D) [A.IsGE 0] :
    Mono (grothendieckEdge G A 1) :=
  (grothendieckNextEdgeShortComplex_exact G A 0).mono_g
    ((isZero_grothendieckEdgeTail_zero G A).eq_zero_of_src _)

end CategoryTheory.Functor

namespace CategoryTheory.InjectiveResolution

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

/-- The first tail of the original mapped-resolution sequence is `G(R¹F X)`. -/
def originalGrothendieckEdgeTailFirstIso {X : C} (I : InjectiveResolution X) :
    G.grothendieckEdgeTail
        ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) 1 ≅
      G.obj ((F.rightDerived 1).obj X) :=
  G.grothendieckEdgeTailFirstIso
      ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) ≪≫
    G.mapIso (mappedCochainPlusHomologyIso F I 1)

end CategoryTheory.InjectiveResolution
