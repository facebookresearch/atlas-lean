/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Input dependence of compact absorption for a smoothed-ReLU node

With smoothing and weight equal to one and bias zero, the node equation is
`x' = 1 + d*x - x²`. The decay estimate for this vector field is uniform on compact
sets of inputs, not on the entire input half-line. Its positive equilibria alone
preclude a common compact absorbing set, even when the entry time can depend on the input.
-/

@[expose] public section

namespace ReliableActivation

/-- At a real input `d`, the unit-smoothed ReLU is `(d + √(d² + 4)) / 2`.
Sources: Anderson, Joshi and Deshpande, *On reaction network implementations of neural networks*,
arXiv:2010.13290v3, §3.2, equation (4) with smoothing parameter one. -/
noncomputable def unitSmoothedRelu (d : ℝ) : ℝ := (d + √(d ^ 2 + 4)) / 2

/-- For any real input `d`, the unit-smoothed ReLU is an equilibrium of `x' = 1 + d*x - x²`.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Example 4.2 and the proof of
Proposition 4.9, with unit weight and smoothing and zero bias. -/
theorem unitSmoothedRelu_stationary (d : ℝ) :
    1 + d * unitSmoothedRelu d - unitSmoothedRelu d ^ 2 = 0 := by
  unfold unitSmoothedRelu
  nlinarith only [Real.sq_sqrt (show 0 ≤ d ^ 2 + 4 by positivity)]

/-- For every nonnegative input `d`, the unit-smoothed ReLU is strictly larger than `d`.
Sources: derived here from Anderson, Joshi and Deshpande, arXiv:2010.13290v3, equation (4). -/
theorem lt_unitSmoothedRelu {d : ℝ} (hd : 0 ≤ d) : d < unitSmoothedRelu d := by
  have h := Real.sqrt_lt_sqrt (sq_nonneg d) (show d ^ 2 < d ^ 2 + 4 by linarith)
  rw [Real.sqrt_sq hd] at h
  unfold unitSmoothedRelu
  linarith

/-- For every compact set `K` of real inputs there is a positive threshold `M` such that
`1 + d*x - x² ≤ -(1/2)*x²` whenever `d ∈ K` and `M < x`.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Definition 4.5(1) and proof of
Proposition 4.9; the coefficient `1/2` is derived here for the unit-smoothed node. -/
theorem unitSmoothedRelu_quadraticDecay {K : Set ℝ} (hK : IsCompact K) :
    ∃ M > (0 : ℝ), ∀ d ∈ K, ∀ x > M, 1 + d * x - x ^ 2 ≤ -(1 / 2) * x ^ 2 := by
  obtain ⟨b, hb⟩ := hK.bddAbove
  refine ⟨2 * (|b| + 1), by positivity, ?_⟩
  intro d hd x hx
  have hdx := mul_le_mul_of_nonneg_right ((hb hd).trans (le_abs_self b))
    (show 0 ≤ x by linarith [abs_nonneg b])
  have hquad := mul_nonneg (sub_nonneg.mpr hx.le) (show 0 ≤ x by linarith [abs_nonneg b])
  nlinarith only [hdx, hquad, hx, abs_nonneg b]

/-- For each compact `K ⊆ ℝ` there exist a positive constant input `d` and a strictly positive
trajectory of `x' = 1 + d*x - x²` defined at all real times that never belongs to `K`.
Sources: the counterexample is derived here from Anderson, Joshi and Deshpande,
arXiv:2010.13290v3, Example 4.2, Definition 4.7(2), and the equilibrium in Proposition 4.9. -/
theorem exists_trajectory_outside_compact {K : Set ℝ} (hK : IsCompact K) :
    ∃ d > (0 : ℝ), ∃ x : ℝ → ℝ, ∀ t, 0 < x t ∧
      HasDerivAt x (1 + d * x t - x t ^ 2) t ∧ x t ∉ K := by
  obtain ⟨b, hb⟩ := hK.bddAbove
  let d := |b| + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have ha := lt_unitSmoothedRelu hd.le
  refine ⟨d, hd, fun _ => unitSmoothedRelu d, fun t => ⟨hd.trans ha, ?_, ?_⟩⟩
  · rw [unitSmoothedRelu_stationary]
    exact hasDerivAt_const t _
  · intro hmem
    have hle : unitSmoothedRelu d ≤ b := hb hmem
    dsimp [d] at ha
    linarith [le_abs_self b]

/-- There is no compact `K ⊆ ℝ` and real-valued entry-time function `T` such that for every
positive input `d`, every nonnegative solution of `x' = 1 + d*x - x²` on `[0, ∞)` belongs to
`K` at all nonnegative times `t ≥ T(d)`. Entry times need not even be positive here.
Sources: derived here as a counterexample to the input-independent compact set in Anderson,
Joshi and Deshpande, arXiv:2010.13290v3, Definition 4.7(2), using Example 4.2. -/
theorem no_common_compact_absorber :
    ¬ ∃ K : Set ℝ, IsCompact K ∧ ∃ T : ℝ → ℝ,
      ∀ d > 0, ∀ x : ℝ → ℝ,
        (∀ t ≥ 0, 0 ≤ x t ∧ HasDerivWithinAt x (1 + d * x t - x t ^ 2) (Set.Ici 0) t) →
        ∀ t ≥ 0, T d ≤ t → x t ∈ K := by
  rintro ⟨K, hK, T, hT⟩
  obtain ⟨d, hd, x, hx⟩ := exists_trajectory_outside_compact hK
  have hsol t (_ht : 0 ≤ t) := And.intro (hx t).1.le ((hx t).2.1.hasDerivWithinAt (s := Set.Ici 0))
  exact (hx (max 0 (T d))).2.2 (hT d hd x hsol _ (le_max_left ..) (le_max_right ..))

end ReliableActivation
