/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Exponential convergence on the nonnegative half-line -/

@[expose] public section

open Filter
open scoped Topology

namespace Asymptotics

/-- A path `x : ℝ → E` in a pseudometric space converges exponentially to `a` on the positive
time half-line (including zero) if `dist (x t) a ≤ C * exp (-(h*t))` for all `t ≥ 0`, for some
positive constants `C` and `h`.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Definition 4.4 (metric form). -/
def ExpConverges {E : Type*} [PseudoMetricSpace E] (x : ℝ → E) (a : E) : Prop :=
  ∃ C > (0 : ℝ), ∃ h > (0 : ℝ), ∀ t ≥ 0, dist (x t) a ≤ C * Real.exp (-(h * t))

/-- Exponential convergence to `a` of a path in a pseudometric space implies convergence to
`a` as time tends to positive infinity.
Sources: derived here from Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Definition 4.4. -/
theorem ExpConverges.tendsto {E : Type*} [PseudoMetricSpace E] {x : ℝ → E} {a : E}
    (hx : ExpConverges x a) : Tendsto x atTop (𝓝 a) := by
  obtain ⟨C, _, h, hh, hb⟩ := hx
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (eventually_atTop.2 ⟨0, hb⟩)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hh)
  simpa [Function.comp_def] using he.const_mul C

/-- A path into a finite product of pseudometric spaces converges exponentially to `a` in the
maximum metric if and only if each coordinate converges exponentially to its component of `a`.
The rates and prefactors in the coordinate hypotheses may differ, including for an empty product.
Sources: derived here from Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Definition 4.4. -/
theorem expConverges_pi_iff {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, PseudoMetricSpace (E i)] {x : ℝ → ∀ i, E i} {a : ∀ i, E i} :
    ExpConverges x a ↔ ∀ i, ExpConverges (fun t => x t i) (a i) := by
  classical
  constructor
  · rintro ⟨C, hC, h, hh, hb⟩ i
    exact ⟨C, hC, h, hh, fun t ht => (dist_pi_le_iff (by positivity)).1 (hb t ht) i⟩
  · intro H
    have aux (s : Finset ι) : ∃ C > (0 : ℝ), ∃ h > (0 : ℝ), ∀ i ∈ s, ∀ t ≥ 0,
        dist (x t i) (a i) ≤ C * Real.exp (-(h * t)) := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_pos, 1, one_pos, by simp⟩
      | @insert i s _ ih =>
        obtain ⟨C, hC, h, hh, hb⟩ := ih
        obtain ⟨D, hD, k, hk, hd⟩ := H i
        refine ⟨max C D, hC.trans_le (le_max_left ..), min h k, lt_min hh hk, ?_⟩
        intro j hj t ht
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact (hd t ht).trans (mul_le_mul (le_max_right ..)
            (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right ..) ht)))
            (Real.exp_pos _).le (hC.le.trans (le_max_left ..)))
        · exact (hb j hj t ht).trans (mul_le_mul (le_max_left ..)
            (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ..) ht)))
            (Real.exp_pos _).le (hC.le.trans (le_max_left ..)))
    obtain ⟨C, hC, h, hh, hb⟩ := aux Finset.univ
    exact ⟨C, hC, h, hh, fun t ht => (dist_pi_le_iff (by positivity)).2
      (fun i => hb i (Finset.mem_univ _) t ht)⟩

end Asymptotics
