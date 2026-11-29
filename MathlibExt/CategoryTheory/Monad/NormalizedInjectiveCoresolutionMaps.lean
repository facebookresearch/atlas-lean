/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.AdjunctionNormalizedInjectiveResolution
public import MathlibExt.AlgebraicTopology.CosimplicialObject.NormalizedInjectiveComparison
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Maps and choices of normalized adjunction injective coresolutions

The original monad coresolution functor gives the literal cochain maps between the earned
normalized injective resolutions. Its canonical point identifications make the
coaugmentation natural. Native injective-descent homotopies compare those maps with any
chosen native descent. Uniform actual coefficient injectivity constructs resolutions for
all objects, and the same maps give the native chosen-resolution functor comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe uC vC uD vD

namespace CategoryTheory.Monad

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F : C ⥤ D} {R : D ⥤ C}

/-- The point identifications intertwine every original coresolution object map. -/
@[reassoc]
theorem coresolutionPointIso_inv_naturality (adj : F ⊣ R) {M N : C} (f : M ⟶ N) :
    f ≫ (coresolutionPointIso adj N).inv =
      (coresolutionPointIso adj M).inv ≫
        ((coresolutionAugmentedFunctor adj.toMonad).map f).left := by
  have hM : (coresolutionPointIso adj M).inv = (𝟙 M : M ⟶ M) := by
    change (eqToIso (show M = M from coresolutionAugmented_point adj.toMonad M)).inv = 𝟙 M
    rfl
  have hN : (coresolutionPointIso adj N).inv = (𝟙 N : N ⟶ N) := by
    change (eqToIso (show N = N from coresolutionAugmented_point adj.toMonad N)).inv = 𝟙 N
    rfl
  rw [hM, hN, coresolutionAugmentedFunctor_map_left]
  simp only [Category.id_comp, Category.comp_id]

/-- The normalized coaugmentation is natural through the original monad coresolution maps. -/
@[reassoc]
theorem normalizedCoresolutionCoaugmentation_naturality (adj : F ⊣ R)
    {M N : C} (f : M ⟶ N) :
    (CochainComplex.single₀ C).map f ≫ normalizedCoresolutionCoaugmentation adj N =
      normalizedCoresolutionCoaugmentation adj M ≫
        (normalizedCoresolutionFunctor adj).map f := by
  let g := (coresolutionAugmentedFunctor adj.toMonad).map f
  have h := NormalizedCoaugmentation.naturality g
  dsimp only [normalizedCoresolutionCoaugmentation, normalizedCoresolutionFunctor]
  calc
    _ = (CochainComplex.single₀ C).map
        (f ≫ (coresolutionPointIso adj N).inv) ≫
          NormalizedCoaugmentation.coaugmentation (coresolutionAugmented adj.toMonad N) := by
      rw [← Category.assoc, ← Functor.map_comp]
    _ = (CochainComplex.single₀ C).map
        ((coresolutionPointIso adj M).inv ≫ g.left) ≫
          NormalizedCoaugmentation.coaugmentation (coresolutionAugmented adj.toMonad N) := by
      rw [coresolutionPointIso_inv_naturality]
    _ = (CochainComplex.single₀ C).map (coresolutionPointIso adj M).inv ≫
        ((CochainComplex.single₀ C).map g.left ≫
          NormalizedCoaugmentation.coaugmentation (coresolutionAugmented adj.toMonad N)) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (CochainComplex.single₀ C).map (coresolutionPointIso adj M).inv ≫
        (NormalizedCoaugmentation.coaugmentation (coresolutionAugmented adj.toMonad M) ≫
          (normalizedCofaceMapComplex C).map g.right) := congrArg (fun k => _ ≫ k) h.symm
    _ = _ := (Category.assoc _ _ _).symm

variable [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]

/-- The literal normalized map satisfies the earned injective-resolution point square. -/
@[reassoc]
theorem adjunctionNormalizedInjectiveResolution_ι_comp_map (adj : F ⊣ R)
    {M N : C} (f : M ⟶ N)
    (hM : ∀ n : ℕ, Injective (F.obj ((monadPow adj.toMonad n).obj M)))
    (hN : ∀ n : ℕ, Injective (F.obj ((monadPow adj.toMonad n).obj N))) :
    (adjunctionNormalizedInjectiveResolution adj M hM).ι ≫
        (normalizedCoresolutionFunctor adj).map f =
      (CochainComplex.single₀ C).map f ≫
        (adjunctionNormalizedInjectiveResolution adj N hN).ι :=
  (normalizedCoresolutionCoaugmentation_naturality adj f).symm

/-- Native descent uniqueness compares the original normalized map with the native chosen
injective descent, without assuming any extra comparison square. -/
def adjunctionNormalizedInjectiveResolutionDescHomotopy (adj : F ⊣ R)
    {M N : C} (f : M ⟶ N)
    (hM : ∀ n : ℕ, Injective (F.obj ((monadPow adj.toMonad n).obj M)))
    (hN : ∀ n : ℕ, Injective (F.obj ((monadPow adj.toMonad n).obj N))) :
    _root_.Homotopy ((normalizedCoresolutionFunctor adj).map f)
      (InjectiveResolution.desc f (adjunctionNormalizedInjectiveResolution adj N hN)
        (adjunctionNormalizedInjectiveResolution adj M hM)) :=
  InjectiveResolution.descHomotopy f
    (I := adjunctionNormalizedInjectiveResolution adj M hM)
    (J := adjunctionNormalizedInjectiveResolution adj N hN)
    ((normalizedCoresolutionFunctor adj).map f)
    (InjectiveResolution.desc f (adjunctionNormalizedInjectiveResolution adj N hN)
      (adjunctionNormalizedInjectiveResolution adj M hM))
    (adjunctionNormalizedInjectiveResolution_ι_comp_map adj f hM hN)
    (InjectiveResolution.desc_commutes f _ _)

/-- The original normalized cochain map and native injective descent induce equal cohomology. -/
theorem adjunctionNormalizedInjectiveResolution_homologyMap_eq_desc (adj : F ⊣ R)
    {M N : C} (f : M ⟶ N)
    (hM : ∀ n : ℕ, Injective (F.obj ((monadPow adj.toMonad n).obj M)))
    (hN : ∀ n : ℕ, Injective (F.obj ((monadPow adj.toMonad n).obj N))) (q : ℕ) :
    HomologicalComplex.homologyMap ((normalizedCoresolutionFunctor adj).map f) q =
      HomologicalComplex.homologyMap
        (InjectiveResolution.desc f (adjunctionNormalizedInjectiveResolution adj N hN)
          (adjunctionNormalizedInjectiveResolution adj M hM)) q :=
  (adjunctionNormalizedInjectiveResolutionDescHomotopy adj f hM hN).homologyMap_eq q

/-- Uniform actual coefficient injectivity constructs injective resolutions for all objects.
This is a construction from inputs rather than a resolution-outcome premise. -/
theorem hasInjectiveResolutions_of_adjunctionCoefficients (adj : F ⊣ R)
    (hD : ∀ M : C, ∀ n : ℕ, Injective (F.obj ((monadPow adj.toMonad n).obj M))) :
    HasInjectiveResolutions C :=
  ⟨fun M => ⟨⟨adjunctionNormalizedInjectiveResolution adj M (hD M)⟩⟩⟩

end CategoryTheory.Monad

end
