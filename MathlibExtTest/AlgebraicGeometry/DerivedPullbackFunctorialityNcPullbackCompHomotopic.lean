/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedPullbackFunctorialityNcPullbackCompHomotopic
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Corollaries of global negative-cyclic pullback homotopies

Symmetry and triple composition, and independence of the lift in the cochain homotopy category.
-/

@[expose] public section

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.DerivedPullbackFunctorialityNcPullbackCompHomotopic

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedAffineFamilies (reindex)
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open MathlibExt.AlgebraicGeometry.DerivedPullbackFunctorialityNcPullbackCompHomotopic
open WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted (ncPullbackOf_homotopic)

universe u

variable {k : Type u} [CommRing k]
variable {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q} {p : ℕ}
  {NC : NegativeCyclicDiagram D.functor (p : ℤ)}

/-- The composite of pullbacks is homotopic to the pullback along the composite. -/
theorem comp_homotopic_symm {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (GX : GlobalNCModel D p NC X) (GY : GlobalNCModel D p NC Y)
    (GZ : GlobalNCModel D p NC Z) :
    Nonempty (Homotopy (ncPullback g GZ GY ≫ ncPullback f GY GX)
      (ncPullback (f ≫ g) GZ GX)) := by
  obtain ⟨H⟩ := ncPullback_comp_homotopic f g GX GY GZ
  exact ⟨H.symm⟩

/-- Pullback along a triple composite is homotopic to the triple composite of pullbacks. -/
theorem comp_homotopic_triple {W X Y Z : Prestack k} (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) (GW : GlobalNCModel D p NC W) (GX : GlobalNCModel D p NC X)
    (GY : GlobalNCModel D p NC Y) (GZ : GlobalNCModel D p NC Z) :
    Nonempty (Homotopy (ncPullback ((f ≫ g) ≫ h) GZ GW)
      (ncPullback h GZ GY ≫ ncPullback g GY GX ≫ ncPullback f GX GW)) := by
  obtain ⟨H1⟩ := ncPullback_comp_homotopic (f ≫ g) h GW GY GZ
  obtain ⟨H2⟩ := ncPullback_comp_homotopic f g GW GX GY
  exact ⟨H1.trans (H2.compLeft (ncPullback h GZ GY))⟩

-- The chosen lift and an arbitrary compatible lift agree in the cochain homotopy category.
example {X Y : Prestack k} (f : X ⟶ Y)
    (GY : GlobalNCModel D p NC Y) (GX : GlobalNCModel D p NC X)
    {ℓ : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram}
    (hℓ : IsNCPullbackLift f GY GX ℓ) :
    (HomotopyCategory.quotient (ModuleCat.{u + 1} k) (.up ℤ)).map (ncPullback f GY GX) =
      (HomotopyCategory.quotient (ModuleCat.{u + 1} k) (.up ℤ)).map
        (ncPullbackOf f GY GX ℓ) := by
  rw [ncPullback_eq_ncPullbackOf]
  obtain ⟨H⟩ := ncPullbackOf_homotopic f GY GX (ncPullbackLift_spec f GY GX) hℓ
  exact HomotopyCategory.eq_of_homotopy _ _ H

end MathlibExtTest.AlgebraicGeometry.DerivedPullbackFunctorialityNcPullbackCompHomotopic
