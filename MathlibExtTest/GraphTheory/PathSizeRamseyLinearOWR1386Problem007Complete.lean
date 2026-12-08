/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.PathSizeRamseyLinearOWR1386Problem007Complete
import Mathlib.Tactic.NormNum

namespace MathlibExt.GraphTheory.PathSizeRamseyLinearOWR1386Problem007CompleteTest

open MathlibExt.GraphTheory.PathSizeRamseyLinearOWR1386Problem007Wanted

/-- Positive test for `sizeRamseyPathSuperlinear_refuted`. -/
example : ¬ sizeRamseyPathSuperlinear :=
  sizeRamseyPathSuperlinear_refuted

/-- Positive test for `sizeRamseyPathSubquadratic_holds` at `ε = 1 / 10`. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), ArrowsPath G n ∧
      (G.edgeSet.ncard : ℝ) ≤ (1 / 10 : ℝ) * n ^ 2 :=
  sizeRamseyPathSubquadratic_holds (1 / 10) (by norm_num)

/-- Concrete positive test: `K₂` arrows `P₂` (any 2-colouring of its single edge yields a
monochromatic copy of `P₂`). -/
example : ArrowsPath (⊤ : SimpleGraph (Fin 2)) 2 := by
  intro c
  refine ⟨c s(0, 1), ⟨⟨⟨id, ?_⟩, Function.injective_id⟩⟩⟩
  intro a b hab
  rw [SimpleGraph.pathGraph_adj] at hab
  rw [colourClass, SimpleGraph.fromEdgeSet_adj]
  fin_cases a <;> fin_cases b <;> simp at hab ⊢
  rw [Sym2.eq_swap]

/-- Genuine negative boundary test: the path `P₃` on 3 vertices does NOT arrow `P₃`, because
colouring edge `(0, 1)` with `false` and edge `(1, 2)` with `true` prevents any monochromatic
copy of `P₃`. -/
example : ¬ ArrowsPath (SimpleGraph.pathGraph 3) 3 := by
  intro h
  let c : Sym2 (Fin 3) → Bool := fun e => decide (e = s(1, 2))
  obtain ⟨b, ⟨f⟩⟩ := h c
  have h01 : (colourClass (SimpleGraph.pathGraph 3) c b).Adj (f 0) (f 1) :=
    f.toHom.map_rel' (show (SimpleGraph.pathGraph 3).Adj 0 1 by
      rw [SimpleGraph.pathGraph_adj]; decide)
  have h12 : (colourClass (SimpleGraph.pathGraph 3) c b).Adj (f 1) (f 2) :=
    f.toHom.map_rel' (show (SimpleGraph.pathGraph 3).Adj 1 2 by
      rw [SimpleGraph.pathGraph_adj]; decide)
  simp only [colourClass, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at h01 h12
  have hne02 : f 0 ≠ f 2 := fun heq => by
    have := f.injective' heq
    exact absurd this (by decide)
  have hne01 : f 0 ≠ f 1 := h01.2
  have hne12 : f 1 ≠ f 2 := h12.2
  have he1 := h01.1.1
  have he2 := h12.1.1
  have hc1 := h01.1.2
  have hc2 := h12.1.2
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he1 he2
  generalize f 0 = x at *
  generalize f 1 = y at *
  generalize f 2 = z at *
  fin_cases x <;> fin_cases y <;> fin_cases z <;> cases b <;> simp [c] at *

end MathlibExt.GraphTheory.PathSizeRamseyLinearOWR1386Problem007CompleteTest
