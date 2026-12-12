/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.LatentTreeKestenStigum
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Small dyadic trees and endpoint conventions -/

@[expose] public section

open LatentTree MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Phylogenetics.SubstitutionModels

private noncomputable def fairBinary : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
    norm_num [Fin.sum_univ_two])

private theorem fair_charpoly (r : ℝ) :
    (gtrRate (fun j => (fairBinary j).toReal) (fun _ _ => 1)).charpoly.eval r = r * (r + 1) := by
  rw [Matrix.charpoly_fin_two]
  norm_num [Matrix.trace, Matrix.diag, Matrix.det_fin_two, gtrRate, fairBinary,
    Finset.sum_erase_eq_sub, Fin.sum_univ_two, Matrix.of_apply]
  ring

example : Nonempty (GTR 2) := by
  refine ⟨⟨fairBinary, fun i => ?_, fun _ _ => 1, fun _ _ => rfl, fun _ _ _ => zero_lt_one,
    ?_, ?_⟩⟩
  · change 0 < ENNReal.ofReal (1 / 2)
    positivity
  · rw [fair_charpoly]
    norm_num
  · intro r hr hchar
    rw [fair_charpoly] at hchar
    rcases mul_eq_zero.mp hchar with h | h <;> linarith

private noncomputable def lengthFixture (h : ℕ) (a b inner : ℝ) : BalancedTree h :=
  ⟨Equiv.refl _, fun e => if e.1.val = 0 then (if e.2 0 then b else a) else inner⟩

-- Redistributing a fixed root-edge sum changes no identifiable length.
example {ε : ℝ} (hε : 0 < ε) :
    Recovers ε (lengthFixture 2 1 3 2) (lengthFixture 2 2 2 2) := by
  refine ⟨fun _ _ _ => Iff.rfl, ?_, ?_⟩
  · norm_num [rootEdgeSum, lengthFixture, hε]
  · intro i l hl
    have hlevel : l = (1 : Fin 2) := Fin.ext (by change l.val = 1; omega)
    subst l
    norm_num [pathEdge, lengthFixture, hε]

-- At the strict accuracy boundary a wrong sum is rejected even when every other edge agrees.
example : ¬ Recovers 1 (lengthFixture 2 1 3 2) (lengthFixture 2 2 3 2) := by
  intro h
  have hs := h.2.1
  norm_num [rootEdgeSum, lengthFixture] at hs

-- Conversely, keeping the root sum cannot hide a wrong non-root-incident length.
example : ¬ Recovers 1 (lengthFixture 2 1 3 2) (lengthFixture 2 2 2 3) := by
  intro h
  have hs := h.2.2 (fun _ => false) (1 : Fin 2) (by decide)
  norm_num [pathEdge, lengthFixture] at hs

example (T : BalancedTree 0) : rootEdgeSum T = 0 := by simp [rootEdgeSum]

example (T : BalancedTree 0) (z : Option (Edge 0) → ℝ) (i : Fin 0 → Bool) :
    gaussianLeaf T z i = z none := by simp [gaussianLeaf]

example {h : ℕ} (T : BalancedTree h) (w : Edge h → ℝ) :
    SameTopology T { T with weight := w } := by intro i j l; rfl

example : ¬ 1 < 2 * Real.exp (-2 * Real.log (Real.sqrt 2)) := by
  rw [one_lt_amplification_iff]
  exact lt_irrefl _

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y Z : Ω → ℝ} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) (hYY : covariance Y Y μ = 1)
    (hc : covariance Z Y μ = 16 / 25) :
    covariance (fun ω => (Y ω + Z ω) / (2 * (4 / 5 : ℝ))) Y μ = 41 / 40 := by
  have h := covariance_parent_estimator_child hY hZ (ρ := 4 / 5) (by norm_num) (by norm_num)
    hYY (by norm_num at hc ⊢; exact hc)
  norm_num at h ⊢
  exact h.1
