/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckFirstTail
import Mathlib.Tactic

/-!
# The five-term sequence from the original Grothendieck edge

For additive left-exact functors `F` and `G`, suppose that `F` takes injective
objects to `G`-acyclic objects. The original mapped injective resolution gives
the exact sequence

`R¹G(F X) ⟶ R¹(F ⋙ G) X ⟶ G(R¹F X) ⟶ R²G(F X) ⟶ R²(F ⋙ G) X`.

Its first map is a monomorphism. The middle term is identified by the actual
lowest-degree computation of the right-derived higher truncation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.InjectiveResolution

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

/-- The five ordinary terms, with arrows transported from the original truncation edge. -/
def originalGrothendieckFiveTermSequence
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) : ComposableArrows E 4 :=
  let S := originalGrothendieckEdgeSequence F G hA I 1
  let e₀ := (G.rightDerived 1).mapIso (F.rightDerivedZeroIsoSelf.app X)
  let e₂ := originalGrothendieckEdgeTailFirstIso F G I
  let e₃ := (G.rightDerived 2).mapIso (F.rightDerivedZeroIsoSelf.app X)
  mk₄ (e₀.inv ≫ S.map' 0 1) (S.map' 1 2 ≫ e₂.hom)
    (e₂.inv ≫ S.map' 2 3 ≫ e₃.hom) (e₃.inv ≫ S.map' 3 4)

/-- The earned bottom and first-tail comparisons identify the two five-term sequences. -/
def originalGrothendieckFiveTermSequenceIso
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) :
    originalGrothendieckEdgeSequence F G hA I 1 ≅
      originalGrothendieckFiveTermSequence F G hA I :=
  isoMk₄ ((G.rightDerived 1).mapIso (F.rightDerivedZeroIsoSelf.app X))
    (Iso.refl _) (originalGrothendieckEdgeTailFirstIso F G I)
    ((G.rightDerived 2).mapIso (F.rightDerivedZeroIsoSelf.app X)) (Iso.refl _)
    (by simp [originalGrothendieckFiveTermSequence, Category.assoc])
    (by simp [originalGrothendieckFiveTermSequence, Category.assoc])
    (by simp [originalGrothendieckFiveTermSequence, Category.assoc])
    (by simp [originalGrothendieckFiveTermSequence, Category.assoc])

/-- The usual five-term Grothendieck edge sequence is exact under source-injective acyclicity. -/
theorem originalGrothendieckFiveTermSequence_exact
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) :
    (originalGrothendieckFiveTermSequence F G hA I).Exact :=
  ComposableArrows.exact_of_iso (originalGrothendieckFiveTermSequenceIso F G hA I)
    (originalGrothendieckEdgeSequence_exact F G hA I 1)

/-- The first map of the five-term sequence is a monomorphism. -/
theorem mono_originalGrothendieckFiveTermSequence_first
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) :
    Mono ((originalGrothendieckFiveTermSequence F G hA I).map' 0 1) := by
  let A := (DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)
  haveI : Mono (G.grothendieckEdge A 1) := G.mono_grothendieckEdge_one A
  change Mono (((G.rightDerived 1).mapIso (F.rightDerivedZeroIsoSelf.app X)).inv ≫
    (((G.rightDerived 1).mapIso (mappedCochainPlusHomologyIso F I 0)).inv ≫
      G.grothendieckEdge A 1 ≫ (originalHyperderivedCompositeIso F G hA I 1).hom))
  infer_instance

end CategoryTheory.InjectiveResolution
