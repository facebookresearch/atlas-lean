/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Bicategory.FreeFunctor.Tactic
/-!
# `functor_coherence` regression tests

Extracted from production `FreeFunctor.Tactic` to keep production free of
embedded examples and `#guard_msgs` checks.

Covers budget honesty (bounded diagnostics `probe_lifts`), pseudofunctor
left-unitor coherence, two-functor chain, and composite associativity
coherence.
-/

namespace CategoryTheory.Bicategory.FreeFunctor.TacticTests

open CategoryTheory
open Bicategory
open FreeFunctorBicategory
open Mathlib.Tactic.FunctorCoherence

universe w v u

section BudgetHonestyRegression
variable {C₀ D₀ : Type u} [Bicategory.{w, v} C₀] [Bicategory.{w, v} D₀] (F : C₀ ⥤ᵖ D₀)
variable {a b : C₀} {f : a ⟶ b}

/--
info: probe_lifts: 3 two-cell subterms, 0 unliftable, 0 minimal, 0 UNKNOWN(budget)
---
info: probe_lifts: 3 one-cell subterms, 0 unliftable, 0 minimal, 0 UNKNOWN(budget)
-/
#guard_msgs (info, drop warning) in
example : F.map₂ (𝟙 f) = 𝟙 (F.map f) := by probe_lifts; functor_coherence

/--
info: probe_lifts: 3 two-cell subterms, 0 unliftable, 0 minimal, 3 UNKNOWN(budget)
---
info: ⚠️ probe_lifts: 3 two-cell queries hit the search budget. Those are NOT verdicts — raise `functorCoherence.searchHeartbeats` and re-run before concluding anything from this report.
---
info: probe_lifts: 3 one-cell subterms, 0 unliftable, 0 minimal, 1 UNKNOWN(budget)
-/
#guard_msgs (info, drop warning) in
set_option functorCoherence.searchHeartbeats 1 in
example : F.map₂ (𝟙 f) = 𝟙 (F.map f) := by
  probe_lifts
  set_option functorCoherence.searchHeartbeats 60000 in functor_coherence

end BudgetHonestyRegression

/-- The pseudofunctor left-unitor axiom, proved by coherence rather than by `F`'s own field. -/
example {C D : Type u} [Bicategory.{w, v} C] [Bicategory.{w, v} D] (F : C ⥤ᵖ D) {a b : C}
    (f : a ⟶ b) :
    F.map₂ (λ_ f).hom =
      (F.mapComp (𝟙 a) f).hom ≫ (F.mapId a).hom ▷ F.map f ≫ (λ_ (F.map f)).hom := by
  functor_coherence

/-- Two formal functors in a chain — outside the reach of Mathlib's `bicategory_coherence`. -/
example {C D E : Type u} [Bicategory.{w, v} C] [Bicategory.{w, v} D] [Bicategory.{w, v} E]
    (F : C ⥤ᵖ D) (G : D ⥤ᵖ E) (a : C) :
    G.map₂ (F.mapId a).inv ≫ G.map₂ (F.mapId a).hom = 𝟙 (G.map (𝟙 (F.obj a))) := by
  functor_coherence

/-- The composite-pseudofunctor associativity coherence: two routes from `G(F((f≫g)≫h))` to
`G(F f) ≫ (G(F g) ≫ G(F h))` through ten constraint cells and two formal functors. -/
example {C D E : Type u} [Bicategory.{w, v} C] [Bicategory.{w, v} D] [Bicategory.{w, v} E]
    (F : C ⥤ᵖ D) (G : D ⥤ᵖ E) {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    G.map₂ (F.map₂ (α_ f g h).hom) ≫ G.map₂ (F.mapComp f (g ≫ h)).hom ≫
        G.map₂ (F.map f ◁ (F.mapComp g h).hom) ≫
        (G.mapComp (F.map f) (F.map g ≫ F.map h)).hom ≫
        G.map (F.map f) ◁ (G.mapComp (F.map g) (F.map h)).hom =
      G.map₂ (F.mapComp (f ≫ g) h).hom ≫ G.map₂ ((F.mapComp f g).hom ▷ F.map h) ≫
        (G.mapComp (F.map f ≫ F.map g) (F.map h)).hom ≫
        (G.mapComp (F.map f) (F.map g)).hom ▷ G.map (F.map h) ≫
        (α_ (G.map (F.map f)) (G.map (F.map g)) (G.map (F.map h))).hom := by
  functor_coherence

end CategoryTheory.Bicategory.FreeFunctor.TacticTests
