/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.CurrentFluctuationTheorem
import Mathlib.Tactic.FinCases

/-!
# Tests for the current fluctuation theorem

A three-state network with a genuine chord and unequal forward and reverse rates exercises
common convergence and affinity-reflected symmetry across different initial states.

Sources: D. Andrieux and P. Gaspard, "Fluctuation theorem for currents and Schnakenberg network
theory", Journal of Statistical Physics 127 (2007) 107–131, arXiv:cond-mat/0512254; equation numbers
are those of the arXiv version (v3): equations (39), (72) and (73); J. Schnakenberg, "Network
theory of microscopic and macroscopic behavior of master equation systems", Reviews of Modern
Physics 48 (1976) 571–585.
-/

namespace DomainsTest.Biology.Biophysics.CurrentFluctuationTheorem

open Filter Topology WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted

private def triangle : SchnakenbergNetwork (Fin 3) Unit where
  W u v := if u = v then 0 else if (u.val + 1) % 3 = v.val then 2 else 1
  T := SimpleGraph.pathGraph 3
  chord _ := (0, 2)

private theorem triangle_valid : triangle.Valid where
  nonneg u v := by
    dsimp [triangle]
    split_ifs <;> norm_num
  pos_iff u v huv := by
    dsimp [triangle]
    simp only [ite_eq_right huv, ite_eq_right (Ne.symm huv)]
    split_ifs <;> norm_num
  isTree := SimpleGraph.isTree_pathGraph_add_one 2
  tree_pos u v huv := by
    have hne := huv.ne
    dsimp [triangle]
    simp only [ite_eq_right hne]
    split_ifs <;> norm_num
  chord_pos l := by
    dsimp [triangle]
    exact ⟨by decide, by norm_num, by decide⟩
  chord_unique u v huv _ htree := by
    dsimp only [triangle] at htree ⊢
    fin_cases u <;> fin_cases v
    all_goals first
      | exact False.elim (huv rfl)
      | exact False.elim (htree (by decide))
      | unfold ExistsUnique; decide

private theorem triangle_all_states (lam : Unit → ℝ) :
    ∃ q : ℝ,
      Tendsto (fun t : ℝ => -(1 / t) * Real.log (triangle.genFun lam t 0)) atTop (𝓝 q) ∧
      Tendsto (fun t : ℝ => -(1 / t) * Real.log (triangle.genFun lam t 1)) atTop (𝓝 q) ∧
      Tendsto (fun t : ℝ => -(1 / t) * Real.log (triangle.genFun lam t 2)) atTop (𝓝 q) ∧
      triangle.Q 0 lam = triangle.Q 2 (fun l => triangle.affinity triangle_valid.isTree l - lam l) := by
  obtain ⟨hconv, hsymm⟩ := Q_symm triangle triangle_valid lam
  obtain ⟨q, hq⟩ := hconv
  refine ⟨q, hq 0, hq 1, hq 2, ?_⟩
  have hinit : triangle.Q 0 lam = triangle.Q 2 lam := by
    rw [SchnakenbergNetwork.Q, SchnakenbergNetwork.Q, (hq 0).limUnder_eq, (hq 2).limUnder_eq]
  exact hinit.trans (hsymm 2)

end DomainsTest.Biology.Biophysics.CurrentFluctuationTheorem
