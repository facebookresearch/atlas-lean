/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxCutConditionalBridge
import Mathlib.Data.Fin.VecNotation

/-!
# The graph model and the weight-matrix model of weighted MAX-CUT: tests

On the triangle with unit weights, the assignment `010` and the vertex set `{1}` have the same
cut weight `2` in both models, and the relaxation bound of the weight-matrix model applies to the
graph cut weight through `cutWeight_eq_gw`.
-/

namespace Cslib.Algorithms.Lean.MaxCut

open MathlibExt.Combinatorics.Optimization.GoemansWilliamson

/-- The graph cut weight of `010` on the triangle is `2`. -/
example : cutWeight (⊤ : SimpleGraph (Fin 3)) (fun _ => (1 : ℝ)) ![false, true, false] = 2 := by
  rw [cutWeight_one, show cutCount (⊤ : SimpleGraph (Fin 3)) ![false, true, false] = 2 by decide]
  norm_num

/-- The same value in the weight-matrix model, for the vertex set `{1}`. -/
example : MathlibExt.Combinatorics.Optimization.GoemansWilliamson.cutWeight
    (weightMatrix (⊤ : SimpleGraph (Fin 3)) fun _ => (1 : ℝ)) {1} = 2 := by
  have h : (Finset.univ.filter fun i : Fin 3 => ![false, true, false] i = true) = {1} := by decide
  rw [← h, ← cutWeight_eq_gw, cutWeight_one,
    show cutCount (⊤ : SimpleGraph (Fin 3)) ![false, true, false] = 2 by decide]
  norm_num

/-- The relaxation bound transfers to graph cuts. -/
example {m : ℕ} (hm : 0 < m) (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] (w : Sym2 (Fin 3) → ℝ)
    (x : Fin 3 → Bool) : cutWeight G w x ≤ relaxationValue (weightMatrix G w) m := by
  rw [cutWeight_eq_gw]
  exact cutWeight_le_relaxationValue hm _ _

end Cslib.Algorithms.Lean.MaxCut
