/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.KanComplexWRetract

/-!
# Clients of the original Kan homotopy-group and weak-equivalence maps

Point labels, every homotopy degree, the group operations and the actual
retract square retain their original definitions and source maps.
-/

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u

noncomputable section

example {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌} (p : X.PtSimplex n x) :
    SSet.PtSimplex.map (𝟙 X) rfl p = p :=
  SSet.PtSimplex.map_id p

example {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌}
    (q : SSet.KanComplex.π n X x) :
    SSet.KanComplex.π.map (𝟙 X) rfl n q = q :=
  SSet.KanComplex.π.map_id_apply q

example {X Y Z : SSet.{u}} {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f.app _ x = y) (hg : g.app _ y = z)
    (n : ℕ) (q : SSet.KanComplex.π n X x) :
    SSet.KanComplex.π.map (f ≫ g) (by simp [hf, hg]) n q =
      SSet.KanComplex.π.map g hg n (SSet.KanComplex.π.map f hf n q) :=
  SSet.KanComplex.π.map_comp f g hf hg q

example {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    {x : X _⦋0⦌} {y : Y _⦋0⦌} (f : X ⟶ Y) (hf : f.app _ x = y) (n : ℕ)
    (a b : SSet.KanComplex.π (n + 1) X x) :
    SSet.KanComplex.π.map f hf (n + 1) (a * b) =
      SSet.KanComplex.π.map f hf (n + 1) a * SSet.KanComplex.π.map f hf (n + 1) b :=
  SSet.KanComplex.π.map_mul f hf n a b

example {X Y : SSet.{u}} {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (f : X ⟶ Y) (hf : f.app _ x = y) (n : ℕ) :
    SSet.KanComplex.π.map f hf n (1 : SSet.KanComplex.π n X x) = 1 :=
  SSet.KanComplex.π.map_one f hf n

example {X : SSet.{u}} [SSet.KanComplex X] : SSet.KanComplex.W (𝟙 X) :=
  SSet.KanComplex.W.id

example {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SSet.KanComplex.W f) (hg : SSet.KanComplex.W g) :
    SSet.KanComplex.W (f ≫ g) :=
  SSet.KanComplex.W.comp hf hg

example {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : SSet.KanComplex.W g) (hfg : SSet.KanComplex.W (f ≫ g)) :
    SSet.KanComplex.W f :=
  SSet.KanComplex.W.of_postcomp hg hfg

example {X Y Z T : SSet.{u}} {f : X ⟶ Y} {g : Z ⟶ T}
    (r : RetractArrow f g) (hg : SSet.KanComplex.W g) : SSet.KanComplex.W f :=
  SSet.KanComplex.W.of_retract r hg
