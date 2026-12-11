/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.FourColorTheorem
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

/-!
# Tests for `MetaMathlibExt.fourColorTheorem`

Checks that `MetaMathlibExt.fourColorTheorem` has the exact target signature and applies to a
concrete planar graph (`K₄`).
-/

namespace MetaMathlibExtTest.Combinatorics.Graph.FourColorTheorem

/-- Exact signature check for `MetaMathlibExt.fourColorTheorem`. -/
example {V : Type} [Fintype V] (G : SimpleGraph V)
    (planar : MetaMathlibExt.IsPlanar G)
    (boundaryLength : V → V → ℕ)
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ 0 < boundaryLength u v) :
    G.Colorable 4 :=
  MetaMathlibExt.fourColorTheorem G planar boundaryLength adj

/-- `K₄` has neither a `K₅` nor a `K₃,₃` minor (only four vertices), so `fourColorTheorem`
gives a 4-coloring. -/
example : (⊤ : SimpleGraph (Fin 4)).Colorable 4 := by
  have h5 : ¬ MetaMathlibExt.HasK5Minor (⊤ : SimpleGraph (Fin 4)) := by
    rintro ⟨S, hne, hdisj, -, -⟩
    choose f hf using hne
    have hinj : Function.Injective f := fun i j hij => by
      by_contra h
      exact hdisj h (f i) (hf i) (hij ▸ hf j)
    have := Fintype.card_le_of_injective f hinj
    simp at this
  have h33 : ¬ MetaMathlibExt.HasK33Minor (⊤ : SimpleGraph (Fin 4)) := by
    rintro ⟨L, R, hL, hR, hLR, hLL, hRR, -, -⟩
    choose fL hfL using hL
    choose fR hfR using hR
    let f : Fin 3 ⊕ Fin 3 → Fin 4 := Sum.elim fL fR
    have hinj : Function.Injective f := by
      rintro (i | i) (j | j) hij
      · change fL i = fL j at hij
        by_contra h
        exact hLL (fun heq => h (congrArg Sum.inl heq)) _ (hfL i) (hij ▸ hfL j)
      · change fL i = fR j at hij
        exact False.elim (hLR i j _ (hfL i) (hij ▸ hfR j))
      · change fR i = fL j at hij
        exact False.elim (hLR j i _ (hfL j) (hij.symm ▸ hfR i))
      · change fR i = fR j at hij
        by_contra h
        exact hRR (fun heq => h (congrArg Sum.inr heq)) _ (hfR i) (hij ▸ hfR j)
    have := Fintype.card_le_of_injective f hinj
    simp at this
  exact MetaMathlibExt.fourColorTheorem (⊤ : SimpleGraph (Fin 4)) ⟨h5, h33⟩
    (fun u v => if u ≠ v then 1 else 0) (fun u v => by by_cases h : u = v <;> simp [h])

end MetaMathlibExtTest.Combinatorics.Graph.FourColorTheorem
