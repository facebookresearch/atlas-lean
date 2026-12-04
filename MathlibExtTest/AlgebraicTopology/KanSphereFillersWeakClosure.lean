/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.KanSphereFiller
import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.KanComplexWColimits
import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.KanComplexWHomotopy

/-!
# Clients of Kan boundary fillers and weak-equivalence closure

The original boundary map, arbitrary homotopy degree, universe inequalities and
well-ordered shape hypotheses are retained in these importing clients.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u v w

noncomputable section

example {F : SSet.{u}} [SSet.KanComplex F] (x₀ : F _⦋0⦌)
    (hπ : ∀ (n : ℕ) (x : F _⦋0⦌), Subsingleton (SSet.KanComplex.π n F x))
    {n : ℕ} (s : (∂Δ[n] : SSet.{u}) ⟶ F) :
    ∃ t : Δ[n] ⟶ F, (SSet.boundary n).ι ≫ t = s :=
  SSet.KanComplex.exists_boundary_filler_of_subsingleton_pi x₀ hπ s

example {X Y : SSet.{u}} [SSet.KanComplex Y] {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) {n : ℕ} {x : X _⦋0⦌} (q : SSet.KanComplex.π n X x) :
    SSet.KanComplex.π.action
      ((SSet.congrMapFundamentalGroupoid H).hom.app (SSet.FundamentalGroupoid.mk x))
      (SSet.KanComplex.π.map f rfl n q) = SSet.KanComplex.π.map g rfl n q :=
  SSet.KanComplex.π.action_map_eq_map_of_homotopy H q

example {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) (g : Y ⟶ X)
    (hX : SSet.Homotopy (f ≫ g) (𝟙 X)) (hY : SSet.Homotopy (g ≫ f) (𝟙 Y)) :
    SSet.KanComplex.W f :=
  SSet.KanComplex.W.of_homotopy f g hX hY

example {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    {f g : X ⟶ Y} (H : SSet.Homotopy f g) : SSet.KanComplex.W f ↔ SSet.KanComplex.W g :=
  SSet.KanComplex.W.iff_of_homotopy H

example [UnivLE.{w, u}] [UnivLE.{v, u}] :
    MorphismProperty.IsStableUnderFilteredColimits.{w, v}
      (SSet.KanComplex.W : MorphismProperty SSet.{u}) :=
  SSet.KanComplex.W.isStableUnderFilteredColimits.{u, v, w}

example (J : Type u) [LinearOrder J] [OrderBot J] [SuccOrder J]
    [WellFoundedLT J] [NoMaxOrder J] :
    MorphismProperty.IsStableUnderTransfiniteCompositionOfShape
      (SSet.KanComplex.W : MorphismProperty SSet.{u}) J :=
  inferInstance

example (n : ℕ) (a : SimplexCategoryᵒᵖ)
    (α : (Δ[n] : SSet.{u}).obj a) (t : (Δ[1] : SSet.{u}).obj a)
    (i : Fin (a.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.homotopyIdConstLast n).h.app a ⟨α, t⟩) i =
      if SSet.stdSimplex.asOrderHom t i = 0 then SSet.stdSimplex.asOrderHom α i
      else Fin.last n :=
  SSet.stdSimplex.homotopyIdConstLast_h_app_apply n a α t i
