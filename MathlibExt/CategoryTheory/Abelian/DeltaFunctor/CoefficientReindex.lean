/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.ChangeIso
public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.MappedConnecting

/-!
# Pullback of cohomological comparison isomorphisms

A comparison between cohomological delta-functors after exact source changes can
be pulled back along another additive functor preserving short exact sequences.
The construction uses the precomposition functor and its composition isomorphisms.
Its degree components, object naturality and connecting squares retain the actual
comparison maps, without auxiliary types for exact inputs or component aliases.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uW vW uA vA uB vB uC vC uD vD

namespace CategoryTheory.CohomologicalDeltaFunctor

variable {W : Type uW} [Category.{vW} W] [Preadditive W]
  {A : Type uA} [Category.{vA} A] [Preadditive A]
  {B : Type uB} [Category.{vB} B] [Preadditive B]
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]

/-- Let `L : W → A`, `R : A → B` and `F : A → C` be additive functors preserving
short exact sequences in preadditive categories. A comparison `R* T ≅ F* U`
pulls back canonically to `(L ⋙ R)* T ≅ (L ⋙ F)* U`, with the source-composition
identifications included on both sides. -/
def precomposeComparisonIso (L : W ⥤ A) [L.Additive]
    (hL : ∀ S : ShortComplex W, S.ShortExact → (S.map L).ShortExact)
    (R : A ⥤ B) [R.Additive] (F : A ⥤ C) [F.Additive]
    (hR : ∀ S : ShortComplex A, S.ShortExact → (S.map R).ShortExact)
    (hF : ∀ S : ShortComplex A, S.ShortExact → (S.map F).ShortExact)
    (T : CohomologicalDeltaFunctor B D) (U : CohomologicalDeltaFunctor C D)
    (e : precompose R hR T ≅ precompose F hF U) :
    precompose (L ⋙ R) (precomposeCompShortExact L R hL hR) T ≅
      precompose (L ⋙ F) (precomposeCompShortExact L F hL hF) U :=
  (precomposeCompIso L R hL hR T).symm ≪≫
    (precomposeFunctor L hL).mapIso e ≪≫ precomposeCompIso L F hL hF U

/-- For the additive exact-source functors and comparison of `precomposeComparisonIso`,
the degree-`q` forward component at `X : W` is the original degree-`q` comparison
at `L(X)`. All source-composition maps have been included in the construction. -/
@[simp]
theorem precomposeComparisonIso_hom_app_app (L : W ⥤ A) [L.Additive]
    (hL : ∀ S : ShortComplex W, S.ShortExact → (S.map L).ShortExact)
    (R : A ⥤ B) [R.Additive] (F : A ⥤ C) [F.Additive]
    (hR : ∀ S : ShortComplex A, S.ShortExact → (S.map R).ShortExact)
    (hF : ∀ S : ShortComplex A, S.ShortExact → (S.map F).ShortExact)
    (T : CohomologicalDeltaFunctor B D) (U : CohomologicalDeltaFunctor C D)
    (e : precompose R hR T ≅ precompose F hF U) (q : ℕ) (X : W) :
    (Hom.app (precomposeComparisonIso L hL R F hR hF T U e).hom q).app X =
      (Hom.app e.hom q).app (L.obj X) := by
  let a := precomposeCompIso L R hL hR T
  let b := (precomposeFunctor L hL).mapIso e
  let c := precomposeCompIso L F hL hF U
  have hh₀ : (precomposeComparisonIso L hL R F hR hF T U e).hom =
      a.inv ≫ b.hom ≫ c.hom :=
    (Iso.trans_hom a.symm (b ≪≫ c)).trans
      (congrArg (fun t => a.inv ≫ t) (Iso.trans_hom b c))
  have hh : (precomposeComparisonIso L hL R F hR hF T U e).hom =
      a.inv ≫ (precomposeFunctor L hL).map e.hom ≫ c.hom :=
    hh₀.trans (congrArg (fun t => a.inv ≫ t ≫ c.hom)
      (Functor.mapIso_hom (precomposeFunctor L hL) e))
  have hx := congrArg (fun t => (Hom.app t q).app X) hh
  have hTail := Hom.comp_app
    (S := precompose L hL (precompose R hR T))
    (T := precompose L hL (precompose F hF U))
    (R := precompose (L ⋙ F) (precomposeCompShortExact L F hL hF) U)
    ((precomposeFunctor L hL).map e.hom) c.hom q
  have hHead := Hom.comp_app
    (S := precompose (L ⋙ R) (precomposeCompShortExact L R hL hR) T)
    (T := precompose L hL (precompose R hR T))
    (R := precompose (L ⋙ F) (precomposeCompShortExact L F hL hF) U)
    a.inv (((precomposeFunctor L hL).map e.hom) ≫ c.hom) q
  have hDegree := hHead.trans (congrArg (fun t => Hom.app a.inv q ≫ t) hTail)
  have hPoint := congrArg (fun t => t.app X) hDegree
  refine hx.trans (hPoint.trans ?_)
  change (Functor.associator L R (T.T q)).hom.app X ≫
    (Functor.whiskerLeft L (Hom.app e.hom q)).app X ≫
    (Functor.associator L F (U.T q)).inv.app X = _
  simp only [Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Category.id_comp]
  exact Category.comp_id ((Hom.app e.hom q).app (L.obj X))

/-- Under the preadditive and exact-source hypotheses of `precomposeComparisonIso`,
the pulled-back comparison is natural in an arbitrary source arrow `f : X → Y`.
The source arrows are exactly `R(L(f))` and `F(L(f))`. -/
theorem precomposeComparisonIso_hom_naturality (L : W ⥤ A) [L.Additive]
    (hL : ∀ S : ShortComplex W, S.ShortExact → (S.map L).ShortExact)
    (R : A ⥤ B) [R.Additive] (F : A ⥤ C) [F.Additive]
    (hR : ∀ S : ShortComplex A, S.ShortExact → (S.map R).ShortExact)
    (hF : ∀ S : ShortComplex A, S.ShortExact → (S.map F).ShortExact)
    (T : CohomologicalDeltaFunctor B D) (U : CohomologicalDeltaFunctor C D)
    (e : precompose R hR T ≅ precompose F hF U) (q : ℕ)
    {X Y : W} (f : X ⟶ Y) :
    (T.T q).map (R.map (L.map f)) ≫
        (Hom.app (precomposeComparisonIso L hL R F hR hF T U e).hom q).app Y =
      (Hom.app (precomposeComparisonIso L hL R F hR hF T U e).hom q).app X ≫
        (U.T q).map (F.map (L.map f)) := by
  rw [precomposeComparisonIso_hom_app_app, precomposeComparisonIso_hom_app_app]
  have h := (Hom.app e.hom q).naturality (L.map f)
  dsimp only [precompose, Functor.comp_obj, Functor.comp_map] at h ⊢
  exact h

/-- For additive exact-source `L,R,F` in preadditive categories, the pulled-back
comparison commutes with every connecting map of a short exact sequence `S` in `W`.
The endpoints are degree `q` at `S.X₃` and degree `q+1` at `S.X₁`. -/
theorem precomposeComparisonIso_connecting (L : W ⥤ A) [L.Additive]
    (hL : ∀ S : ShortComplex W, S.ShortExact → (S.map L).ShortExact)
    (R : A ⥤ B) [R.Additive] (F : A ⥤ C) [F.Additive]
    (hR : ∀ S : ShortComplex A, S.ShortExact → (S.map R).ShortExact)
    (hF : ∀ S : ShortComplex A, S.ShortExact → (S.map F).ShortExact)
    (T : CohomologicalDeltaFunctor B D) (U : CohomologicalDeltaFunctor C D)
    (e : precompose R hR T ≅ precompose F hF U)
    (q : ℕ) (S : ShortComplex W) (hS : S.ShortExact) :
    (T.connecting q).app
        ⟨S.map (L ⋙ R), precomposeCompShortExact L R hL hR S hS⟩ ≫
        (Hom.app (precomposeComparisonIso L hL R F hR hF T U e).hom (q + 1)).app S.X₁ =
      (Hom.app (precomposeComparisonIso L hL R F hR hF T U e).hom q).app S.X₃ ≫
        (U.connecting q).app
          ⟨S.map (L ⋙ F), precomposeCompShortExact L F hL hF S hS⟩ := by
  exact DeltaFunctor.System.comm
    (precomposeComparisonIso L hL R F hR hF T U e).hom.hom q ⟨S, hS⟩

end CategoryTheory.CohomologicalDeltaFunctor
