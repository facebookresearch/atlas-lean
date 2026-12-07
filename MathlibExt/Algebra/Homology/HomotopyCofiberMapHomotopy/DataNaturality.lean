/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.SourceData

/-!
# Naturality of the related two-step source boundary

The signed source boundary commutes with following its components by a
chain map, precomposing them with a source chain map, and applying an
additive functor. These equations use the actual related paths, including
the zero incoming and outgoing contributions at boundary indices.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w

namespace HomologicalComplex.homotopyCofiber.MapHomotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F F' K K' : HomologicalComplex C c}

/-- Follow every component of the second source data by the target chain map. -/
def postcompose (γ : SecondSourceData F K) (k : K ⟶ K') : SecondSourceData F K' :=
  fun i j h => γ i j h ≫ k.f j

/-- Precompose every component by the source chain map. -/
def precompose (γ : SecondSourceData F K) (a : F' ⟶ F) : SecondSourceData F' K :=
  fun i j h => a.f i ≫ γ i j h

@[reassoc]
theorem boundary_postcompose (γ : SecondSourceData F K) (k : K ⟶ K')
    (i j : ι) (hji : c.Rel j i) :
    boundary (postcompose γ k) i j hji = boundary γ i j hji ≫ k.f j := by
  by_cases hp : c.Rel (c.prev j) j <;> by_cases hn : c.Rel i (c.next i)
  all_goals simp [boundary, incoming, outgoing, postcompose, hp, hn,
    Category.assoc, k.comm (c.prev j) j, Preadditive.sub_comp]

@[reassoc]
theorem boundary_precompose (γ : SecondSourceData F K) (a : F' ⟶ F)
    (i j : ι) (hji : c.Rel j i) :
    boundary (precompose γ a) i j hji = a.f i ≫ boundary γ i j hji := by
  by_cases hp : c.Rel (c.prev j) j <;> by_cases hn : c.Rel i (c.next i)
  all_goals simp [boundary, incoming, outgoing, precompose, hp, hn,
    Category.assoc, a.comm i (c.next i), Preadditive.comp_sub]

variable {D : Type u'} [Category.{v'} D] [Preadditive D]
  (J : C ⥤ D) [J.Additive]

/-- Apply an additive functor to the actual second source components. -/
def mapCoefficients (γ : SecondSourceData F K) :
    SecondSourceData ((J.mapHomologicalComplex c).obj F) ((J.mapHomologicalComplex c).obj K) :=
  fun i j h => J.map (γ i j h)

/-- The signed second source boundary is preserved by additive coefficient change. -/
theorem boundary_mapCoefficients (γ : SecondSourceData F K)
    (i j : ι) (hji : c.Rel j i) :
    boundary (mapCoefficients J γ) i j hji = J.map (boundary γ i j hji) := by
  by_cases hp : c.Rel (c.prev j) j <;> by_cases hn : c.Rel i (c.next i)
  all_goals simp [boundary, incoming, outgoing, mapCoefficients, hp, hn,
    Functor.map_sub, Functor.map_comp]

end HomologicalComplex.homotopyCofiber.MapHomotopy
