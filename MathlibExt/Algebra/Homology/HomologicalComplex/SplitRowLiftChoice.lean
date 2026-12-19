/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitRowLifting
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitProjectiveHomotopy

/-!
# Choice independence of split-row lifts

The actual row lifts built from two source splittings satisfy the same
factorization equation. If the relative map is monic on homology, that
equation forces equality of the induced homology maps. Projective source
homology, earned from its splitting and projective terms, gives a
constructed homotopy between the lifts without a target splitting.

Only projective source terms are required by the lift constructor. The
splittings and the monic homology maps are actual mathematical data; an
epimorphism of complexes alone does not imply homotopy uniqueness.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K L M : HomologicalComplex C c}
  [∀ i, Projective (K.X i)]

/-- In an abelian category, let `K` have projective terms and let
`s₁`, `s₂` split `K`. For `e : L → M` epic on terms and cycles and an
actual map `a : K → M`, the lifts obtained from either splitting have
the same composite with `e`, namely `a`. -/
theorem Splitting.liftMap_choices_comp
    (s₁ s₂ : Splitting K) (e : L ⟶ M)
    [∀ i, Epi (e.f i)] [∀ i, Epi (cyclesMap e i)] (a : K ⟶ M) :
    s₁.liftMap e a ≫ e = s₂.liftMap e a ≫ e := by
  rw [s₁.liftMap_comp e a, s₂.liftMap_comp e a]

/-- For the same relative row datum `e`, `a`, suppose `e` is epic on
terms and cycles and monic on actual homology. Two source splittings
determine a homotopy between their constructed lifts. Source homology is
a strict retract of its projective term, and its equality follows from
the two factorization laws. No target splitting or reader equation is
supplied. -/
def Splitting.liftMapChoiceHomotopy
    (s₁ s₂ : Splitting K) (e : L ⟶ M)
    [∀ i, Epi (e.f i)] [∀ i, Epi (cyclesMap e i)]
    [∀ i, Mono (homologyMap e i)] (a : K ⟶ M) :
    Homotopy (s₁.liftMap e a) (s₂.liftMap e a) := by
  letI : ∀ i, Projective (K.homology i) := fun i =>
    (show Retract (K.homology i) (K.X i) from
      { i := s₁.homologyInclusion.f i
        r := s₁.homologyProjection.f i
        retract := by
          simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
            congrArg (fun b : homologyZeroComplex K ⟶ homologyZeroComplex K => b.f i)
              s₁.homologyInclusion_homologyProjection }).projective
  apply s₁.homotopyOfHomologyEqOfProjectiveHomology (s₁.liftMap e a) (s₂.liftMap e a)
  intro i
  apply (cancel_mono (homologyMap e i)).1
  simpa only [← homologyMap_comp] using
    congrArg (fun b => homologyMap b i) (s₁.liftMap_choices_comp s₂ e a)

/-- If an original map `u : U → K` is followed by either split-row lift
of `a : K → M` through `e : L → M`, both original composites remain the
strict prescribed map `u ≫ a`. This unit or augmentation equation is
independent of the source splitting and uses the actual lift factorization. -/
@[reassoc]
theorem Splitting.comp_liftMap_comp
    {U : HomologicalComplex C c} (s : Splitting K) (e : L ⟶ M)
    [∀ i, Epi (e.f i)] [∀ i, Epi (cyclesMap e i)]
    (a : K ⟶ M) (u : U ⟶ K) :
    (u ≫ s.liftMap e a) ≫ e = u ≫ a := by
  rw [Category.assoc, s.liftMap_comp e a]

end HomologicalComplex
