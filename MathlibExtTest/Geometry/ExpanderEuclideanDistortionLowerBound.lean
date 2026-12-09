/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ExpanderEuclideanDistortionLowerBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for logarithmic Euclidean distortion

`MathlibExtTest.Geometry.ExpanderEuclideanDistortionLowerBound.cardinality_bound` derives a bound
on the number of vertices from an upper bound on distortion.
`MathlibExtTest.Geometry.ExpanderEuclideanDistortionLowerBound.complete_graph_bound` applies the
result to the complete graph on four vertices, with degree three and spectral parameter `1 / 3`.
`MathlibExtTest.Geometry.ExpanderEuclideanDistortionLowerBound.coordinate_embedding_bound` uses
its embedding into four distinct coordinate vectors in `ℓ₂`.
-/

namespace MathlibExtTest.Geometry.ExpanderEuclideanDistortionLowerBound

open MathlibExt.Geometry.ExpanderEuclideanDistortionLowerBoundWanted
open MathlibExt.Combinatorics.SpectralExpander

public theorem cardinality_bound (d : ℕ) (lam : ℝ) (hd : 3 ≤ d)
    (hlam : 0 ≤ lam) (hl : lam < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
      2 ≤ Fintype.card V → IsSpectralExpander G d lam →
      ∀ (f : V → ↥(lp (fun _ : ℕ => ℝ) 2)), Function.Injective f →
      ∀ D : ℝ, expansion G f * contraction G f ≤ D →
        (Fintype.card V : ℝ) ≤ Real.exp (D / c) := by
  obtain ⟨c, hc, h⟩ := expanderEuclideanDistortionLowerBound d lam hd hlam hl
  refine ⟨c, hc, ?_⟩
  intro V _ _ G _ hG hn hexp f hf D hD
  have hlog : Real.log (Fintype.card V : ℝ) ≤ D / c := by
    apply (le_div_iff₀ hc).mpr
    have hbound := h V G hG hn hexp f hf
    nlinarith
  exact Real.le_exp_of_log_le hlog

private theorem complete_graph_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Fin 4 → ↥(lp (fun _ : ℕ => ℝ) 2),
      Function.Injective f → c * Real.log 4 ≤
        expansion (⊤ : SimpleGraph (Fin 4)) f * contraction (⊤ : SimpleGraph (Fin 4)) f := by
  obtain ⟨c, hc, h⟩ := expanderEuclideanDistortionLowerBound 3 (1 / 3) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨c, hc, ?_⟩
  intro f hf
  have hexp : IsSpectralExpander (⊤ : SimpleGraph (Fin 4)) 3 (1 / 3) := by
    convert isSpectralExpander_top (V := Fin 4) (by norm_num) using 1 <;> norm_num
  simpa using h (Fin 4) ⊤ SimpleGraph.connected_top (by norm_num) hexp f hf

private theorem coordinate_embedding_bound :
    ∃ c : ℝ, 0 < c ∧ c * Real.log 4 ≤
      expansion (⊤ : SimpleGraph (Fin 4)) (fun v => lp.single 2 (v : ℕ) (1 : ℝ)) *
        contraction (⊤ : SimpleGraph (Fin 4)) (fun v => lp.single 2 (v : ℕ) (1 : ℝ)) := by
  obtain ⟨c, hc, h⟩ := complete_graph_bound
  refine ⟨c, hc, h _ ?_⟩
  intro u v heq
  by_contra huv
  have hval : (u : ℕ) ≠ (v : ℕ) := Fin.val_injective.ne huv
  have hcoord := congrArg (fun z : ↥(lp (fun _ : ℕ => ℝ) 2) => z (u : ℕ)) heq
  simp [lp.single_apply, hval] at hcoord

end MathlibExtTest.Geometry.ExpanderEuclideanDistortionLowerBound
