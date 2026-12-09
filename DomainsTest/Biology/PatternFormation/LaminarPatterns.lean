/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PatternFormation.LaminarPatterns
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for laminar steady states

A four-cell periodic complete graph has one same-type and two other-type neighbors per cell.
The characteristic `2 / (1 + u^4)` tests both implications and both layer types.

Sources: J. W. Moore, T. C. Dale, T. E. Woolley, "Algebraic framework for determining
laminar pattern bifurcations by lateral-inhibition in 2D and 3D bilayer geometries",
arXiv:2104.12142 (2021), sections "Theory" and "Theoretical results",
https://doi.org/10.48550/arXiv.2104.12142; published as "Polarity-driven laminar pattern
formation by lateral-inhibition in 2D and 3D bilayer geometries", IMA Journal of Applied
Mathematics (2022), https://doi.org/10.1093/imamat/hxac011.
-/

namespace DomainsTest.Biology.PatternFormation.LaminarPatterns

open WantedExt.Biology.LaminarPatternsWanted
open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

private abbrev graph : SimpleGraph (ZMod 2 × Bool) := ⊤

private noncomputable def characteristic (u : ℝ) : ℝ := 2 / (1 + u ^ 4)

private noncomputable def state (u : ℝ) : Fin 1 → ℝ := fun _ => characteristic u

private def output (x : Fin 1 → ℝ) : ℝ := x 0

private noncomputable def dynamics (p : (Fin 1 → ℝ) × ℝ) : Fin 1 → ℝ :=
  fun _ => characteristic p.2 - p.1 0

private theorem characteristic_smooth : ContDiff ℝ 1 characteristic := by
  unfold characteristic
  fun_prop (disch := intro x; positivity)

private theorem characteristic_positive (u : ℝ) : 0 < characteristic u := by
  unfold characteristic
  positivity

private theorem characteristic_antitone : AntitoneOn characteristic (Set.Ici 0) := by
  intro u hu v hv huv
  unfold characteristic
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact add_le_add le_rfl (pow_le_pow_left₀ hu huv 4)

private theorem characteristic_bounded : BddAbove (characteristic '' Set.Ici 0) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨u, _, rfl⟩
  unfold characteristic
  apply (div_le_iff₀ (by positivity : 0 < 1 + u ^ 4)).mpr
  have hp : 0 ≤ u ^ 4 := by positivity
  nlinarith only [hp]

private theorem characteristic_derivative : deriv characteristic 1 = -2 := by
  have hd : HasDerivAt characteristic (-2) 1 := by
    convert (hasDerivAt_const (1 : ℝ) (2 : ℝ)).div
      (((hasDerivAt_id (1 : ℝ)).pow 4).const_add 1) (by norm_num) using 1
    · funext u
      rfl
    · norm_num
  exact hd.deriv

private theorem neighbor_counts : ∀ i : ZMod 2 × Bool,
    ((graph.neighborFinset i).filter (fun j => j.2 = i.2)).card = 1 ∧
    ((graph.neighborFinset i).filter (fun j => j.2 ≠ i.2)).card = 2 := by
  decide

private theorem graph_periodic : ∀ (a : ZMod 2) (i j : ZMod 2 × Bool),
    graph.Adj (a + i.1, i.2) (a + j.1, j.2) ↔ graph.Adj i j := by
  decide

private theorem graph_equitable : IsEquitableColoring graph Prod.snd := by
  unfold IsEquitableColoring neighborFeatures
  decide

private theorem graph_reduced_bipartite : (graph.map Prod.snd).IsBipartite := by
  refine ⟨(fun b => if b then (1 : Fin 2) else 0), ?_⟩
  intro u v huv
  have hne : u ≠ v := (graph.map Prod.snd).ne_of_adj huv
  cases u <;> cases v <;> simp_all

private theorem model_hypotheses :
    (((1 / 2 : ℝ) < 2 ∧
      (1 / 2 : ℝ) < ((|deriv characteristic 1| - 1) / (|deriv characteristic 1| + 1)) *
        (1 / ((1 : ℝ) / 2))) →
      ∃ uL uB : ℝ, 0 < uL ∧ 0 < uB ∧ uL ≠ uB ∧ state uL ≠ state uB ∧
        ∀ i : ZMod 2 × Bool,
          weightedInput graph 1 2 (1 / 2) 1 output (laminarState (state uL) (state uB)) i =
            (if i.2 then uL else uB) ∧
          dynamics (laminarState (state uL) (state uB) i,
            weightedInput graph 1 2 (1 / 2) 1 output
              (laminarState (state uL) (state uB)) i) = 0) ∧
    ((∃ w : ℝ, 0 < w ∧
      w < ((|deriv characteristic 1| - 1) / (|deriv characteristic 1| + 1)) *
        (1 / ((1 : ℝ) / 2))) → 1 < |deriv characteristic 1|) := by
  simpa only [Nat.cast_one, Nat.cast_ofNat, one_mul, mul_one] using
    exists_laminar_steadyState (ZMod 2) graph SimpleGraph.connected_top graph_periodic
      (by decide) 1 2 (by decide) (by decide) (1 / 2) 1 (by norm_num) (by norm_num)
      neighbor_counts graph_equitable graph_reduced_bipartite 1 dynamics output
      (by unfold dynamics characteristic; fun_prop (disch := intro x; positivity))
      (by unfold output; fun_prop) state characteristic
      (by intro u _; funext j; simp [dynamics, state])
      (by intro _ _; rfl) characteristic_smooth.contDiffOn
        (by intro u _; exact characteristic_positive u) characteristic_bounded
      characteristic_antitone 1 (by norm_num) (by norm_num [characteristic])

private theorem positive_weight_requires_slope : 1 < |deriv characteristic 1| := by
  apply model_hypotheses.2
  refine ⟨1 / 2, by norm_num, ?_⟩
  norm_num [characteristic_derivative]

private theorem heterogeneous_equilibria :
    ∃ uL uB : ℝ, 0 < uL ∧ 0 < uB ∧ uL ≠ uB ∧ state uL ≠ state uB ∧
      (∀ i : ZMod 2 × Bool,
        weightedInput graph 1 2 (1 / 2) 1 output (laminarState (state uL) (state uB)) i =
          (if i.2 then uL else uB) ∧
        dynamics (laminarState (state uL) (state uB) i,
          weightedInput graph 1 2 (1 / 2) 1 output
            (laminarState (state uL) (state uB)) i) = 0) := by
  apply model_hypotheses.1
  norm_num [characteristic_derivative]

private theorem both_layers :
    ∃ uL uB : ℝ, uL ≠ uB ∧ state uL ≠ state uB ∧
      weightedInput graph 1 2 (1 / 2) 1 output (laminarState (state uL) (state uB))
        (0, true) = uL ∧
      weightedInput graph 1 2 (1 / 2) 1 output (laminarState (state uL) (state uB))
        (1, false) = uB ∧
      dynamics (state uL, uL) = 0 ∧ dynamics (state uB, uB) = 0 := by
  obtain ⟨uL, uB, _, _, hne, hstates, hsteady⟩ := heterogeneous_equilibria
  have hL := hsteady (0, true)
  have hB := hsteady (1, false)
  refine ⟨uL, uB, hne, hstates, ?_, ?_, ?_, ?_⟩
  · simpa using hL.1
  · simpa using hB.1
  · simpa only [laminarState, ↓reduceIte, hL.1] using hL.2
  · simpa only [laminarState, Bool.false_eq_true, ↓reduceIte, hB.1] using hB.2

end DomainsTest.Biology.PatternFormation.LaminarPatterns
