/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyFunctor

/-!
# Homology detects homotopy between split complexes

For complexes of an arbitrary shape in a preadditive category, actual
splittings contract each complex onto its zero-differential homology
complex. The middle map in this contraction is the original induced
homology map, as follows from the cycle section and homology quotient.
Consequently equal homology maps give a constructed chain homotopy.

The construction also compares the normal forms obtained from two
different splittings. It uses neither projectivity nor an inverse chosen
from an anticipated comparison isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}
  [∀ i, K.HasHomology i] [∀ i, L.HasHomology i]

/-- For split complexes of an arbitrary shape, `f : K → L` is homotopic
to the actual homology map between their splitting models. The homotopy
is the composite of the two given splitting contractions; its middle
map is identified by the original cycle and homology quotient maps. -/
def Splitting.homotopyToHomologyNormalForm
    (s : Splitting K) (t : Splitting L) (f : K ⟶ L) :
    Homotopy f
      (s.homologyProjection ≫ homologyZeroComplexMap f ≫ t.homologyInclusion) := by
  let hs : Homotopy f ((s.homologyProjection ≫ s.homologyInclusion) ≫ f) :=
    (s.homotopyIdHomologyProjectionInclusion.symm.compRightId f).symm
  let ht : Homotopy ((s.homologyProjection ≫ s.homologyInclusion) ≫ f)
      (((s.homologyProjection ≫ s.homologyInclusion) ≫ f) ≫
        (t.homologyProjection ≫ t.homologyInclusion)) :=
    (t.homotopyIdHomologyProjectionInclusion.symm.compLeftId
      ((s.homologyProjection ≫ s.homologyInclusion) ≫ f)).symm
  refine (hs.trans ht).trans (Homotopy.ofEq ?_)
  calc
    _ = s.homologyProjection ≫
        (s.homologyInclusion ≫ f ≫ t.homologyProjection) ≫ t.homologyInclusion := by
      simp only [Category.assoc]
    _ = _ := by rw [s.homologyInclusion_comp_map_comp_projection t f]

/-- Actual splittings of `K`, `L` turn equality of the original homology
maps of `f`, `g` into a chain homotopy. No termwise isomorphism, bound, or
pre-existing homotopy is required. -/
def Splitting.homotopyOfHomologyEq
    (s : Splitting K) (t : Splitting L) (f g : K ⟶ L)
    (h : ∀ i, homologyMap f i = homologyMap g i) : Homotopy f g := by
  have hm : homologyZeroComplexMap f = homologyZeroComplexMap g := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact h i
  exact (s.homotopyToHomologyNormalForm t f).trans
    ((Homotopy.ofEq (by rw [hm])).trans
      (s.homotopyToHomologyNormalForm t g).symm)

/-- Between two complexes with actual splittings, a chain homotopy
exists exactly when their maps induce the same morphisms on the
original homology objects. The reverse implication uses the constructed
splitting homotopy, and the forward implication is native homotopy
invariance of homology. -/
theorem Splitting.nonempty_homotopy_iff_homologyMap_eq
    (s : Splitting K) (t : Splitting L) (f g : K ⟶ L) :
    Nonempty (Homotopy f g) ↔ ∀ i, homologyMap f i = homologyMap g i := by
  constructor
  · rintro ⟨h⟩ i
    exact h.homologyMap_eq i
  · intro h
    exact ⟨s.homotopyOfHomologyEq t f g h⟩

/-- For the same actual map `f : K → L`, the homology normal forms
computed using two pairs of splittings are homotopic. Both maps retain
the original induced homology map; the comparison is constructed through
`f` and the actual splitting contractions. -/
def Splitting.homotopyHomologyNormalForms
    (s₁ s₂ : Splitting K) (t₁ t₂ : Splitting L) (f : K ⟶ L) :
    Homotopy
      (s₁.homologyProjection ≫ homologyZeroComplexMap f ≫ t₁.homologyInclusion)
      (s₂.homologyProjection ≫ homologyZeroComplexMap f ≫ t₂.homologyInclusion) :=
  (s₁.homotopyToHomologyNormalForm t₁ f).symm.trans
    (s₂.homotopyToHomologyNormalForm t₂ f)

section Relative

variable {M : HomologicalComplex C c} [∀ i, M.HasHomology i]

/-- Let `f`, `g : K → L` have the same composite with `e : L → M`, and
assume every actual induced map `Hᵢ(e)` is monic. For actual splittings of
`K`, `L`, these factorization equations give a chain homotopy from `f` to
`g`: homology equality is earned by cancellation of `Hᵢ(e)`. -/
def Splitting.homotopyOfSameComposite
    (s : Splitting K) (t : Splitting L) (e : L ⟶ M)
    [∀ i, Mono (homologyMap e i)] (f g : K ⟶ L) (h : f ≫ e = g ≫ e) :
    Homotopy f g := by
  apply s.homotopyOfHomologyEq t f g
  intro i
  apply (cancel_mono (homologyMap e i)).1
  simpa only [← homologyMap_comp] using congrArg (fun a => homologyMap a i) h

end Relative

end HomologicalComplex
