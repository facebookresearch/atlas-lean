/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.WindowSum

/-!
# Tails of the offset sums

The tail `∑_{|y_ℓ| > R} w_ℓ e^{L |y_ℓ|}` of the offset sums is at most `e^{L h}` times the
integral of `G e^{L |·|}` over `|y| ≥ R - 1`, once `R ≥ R₀ + 1` with `R₀` past the monotone tails
of `G` and `h ≤ 1`; that integral tends to `0` as `R → ∞`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory Set Filter Topology

namespace TailSum

variable {m : ℕ+}

-- The tail integrand.
noncomputable def tailF (G : ℝ → ℝ) (L R : ℝ) (y : ℝ) : ℝ :=
  {y : ℝ | R - 1 ≤ |y|}.indicator (fun y => G y * Real.exp (L * |y|)) y

theorem tailF_nonneg {G : ℝ → ℝ} (hG0 : ∀ y, 0 ≤ G y) (L R y : ℝ) : 0 ≤ tailF G L R y := by
  unfold tailF
  exact indicator_nonneg (fun y _ => mul_nonneg (hG0 y) (Real.exp_pos _).le) y

theorem integrable_tailF {G : ℝ → ℝ} {L : ℝ} (hint : Integrable fun y => G y * Real.exp (L * |y|))
    (R : ℝ) : Integrable (tailF G L R) :=
  hint.indicator (measurableSet_le measurable_const continuous_abs.measurable)

-- The tail integral tends to zero.
theorem tendsto_integral_tailF {G : ℝ → ℝ} {L : ℝ} (hG0 : ∀ y, 0 ≤ G y)
    (hint : Integrable fun y => G y * Real.exp (L * |y|)) :
    Tendsto (fun R : ℝ => ∫ y, tailF G L R y) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (F := fun R => tailF G L R) (f := fun _ => (0 : ℝ))
    (bound := fun y => G y * Real.exp (L * |y|))
    (Eventually.of_forall fun R => (integrable_tailF hint R).aestronglyMeasurable)
    (Eventually.of_forall fun R => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (tailF_nonneg hG0 L R y)]
      unfold tailF
      exact indicator_le_self' (fun y _ => mul_nonneg (hG0 y) (Real.exp_pos _).le) y)
    hint (Eventually.of_forall fun y => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (|y| + 1)] with R hR
      unfold tailF
      rw [indicator_of_notMem (by simp only [mem_ofPred_eq, not_le]; linarith)])
  simpa using h

-- **Tail bound.**
theorem tail_le {K : ℕ} (hK : 1 < K) {G : ℝ → ℝ} (hG0 : ∀ y, 0 ≤ G y) {R₀ L R : ℝ}
    (hR₀ : 0 ≤ R₀) (hL : 0 ≤ L) (hGr : AntitoneOn G (Ici R₀)) (hGl : MonotoneOn G (Iic (-R₀)))
    (hint : Integrable fun y => G y * Real.exp (L * |y|)) (hR : R₀ + 1 ≤ R)
    (hh1 : spacing m * Real.log K ≤ 1) :
    ∑ ℓ, (if |MutSplit.ycoord K m ℓ| ≤ R then 0 else
        Slopes.wt K m G ℓ * Real.exp (L * |MutSplit.ycoord K m ℓ|)) ≤
      2 * Real.exp L * ∫ y, tailF G L R y := by
  set h := spacing m * Real.log K with hhdef
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hδ : 0 < spacing m := by unfold spacing; positivity
  have hh : 0 < h := mul_pos hδ hlogK
  set F : ℝ → ℝ := fun r => if |r * Real.log K| ≤ R then 0 else
    spacing m * Real.log K * G (r * Real.log K) * Real.exp (L * |r * Real.log K|)
  have hF0 : ∀ r, 0 ≤ F r := fun r => by
    simp only [F]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg hh.le (hG0 _)) (Real.exp_pos _).le
  have heq : ∑ ℓ, (if |MutSplit.ycoord K m ℓ| ≤ R then 0 else
      Slopes.wt K m G ℓ * Real.exp (L * |MutSplit.ycoord K m ℓ|)) =
      ∑ ℓ, F (Grid.rep (trait m ℓ - trait m 0)) := by
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have h0 : trait m ℓ - trait m 0 = trait m ℓ := by simp [trait]
    rw [h0]; rfl
  obtain ⟨s, hs⟩ := Grid.exists_sum_eq m 0 F
  rw [heq, hs]
  have hI0 : 0 ≤ ∫ y, tailF G L R y := integral_nonneg (tailF_nonneg hG0 L R)
  have heL : Real.exp (L * h) ≤ Real.exp L := Real.exp_le_exp.2 (by nlinarith)
  -- Right and left parts.
  have hright : ∑ ℓ' ∈ s.filter (fun ℓ' : ℤ => R < h * ℓ'), F (ℓ' * spacing m) ≤
      Real.exp L * ∫ y, tailF G L R y := by
    calc ∑ ℓ' ∈ s.filter (fun ℓ' : ℤ => R < h * ℓ'), F (ℓ' * spacing m)
        ≤ ∑ ℓ' ∈ s.filter (fun ℓ' : ℤ => R < h * ℓ'), Real.exp (L * h) *
            ∫ y in Ico (h * ℓ' + -h) (h * ℓ' + -h + h), tailF G L R y := by
          refine Finset.sum_le_sum fun ℓ' hℓ' => ?_
          have h1 := (Finset.mem_filter.1 hℓ').2
          have hy : (ℓ' : ℝ) * spacing m * Real.log K = h * ℓ' := by simp only [h]; ring
          simp only [F]
          have hnot : ¬ |h * ℓ'| ≤ R := by rw [abs_of_pos (by linarith)]; linarith
          rw [hy]; simp only [hnot, ↓reduceIte]
          have := Riemann.right_term_le hL hh hR₀ hGr hG0 hint (a := h * ℓ') (by linarith)
          rw [show h * (ℓ' : ℝ) + -h + h = h * ℓ' by ring, ← sub_eq_add_neg]
          rw [setIntegral_congr_fun measurableSet_Ico (g := fun y => G y * Real.exp (L * |y|))
            fun y hy => by
              unfold tailF
              rw [indicator_of_mem (by
                simp only [mem_ofPred_eq]
                rw [abs_of_pos (by linarith [hy.1])]; linarith [hy.1])]]
          calc spacing m * Real.log K * G (h * ℓ') * Real.exp (L * |h * ℓ'|)
              = h * (G (h * ℓ') * Real.exp (L * |h * ℓ'|)) := by simp only [h]; ring
            _ ≤ _ := this
      _ = Real.exp (L * h) * ∑ ℓ' ∈ s.filter (fun ℓ' : ℤ => R < h * ℓ'),
            ∫ y in Ico (h * ℓ' + -h) (h * ℓ' + -h + h), tailF G L R y :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp L * ∫ y, tailF G L R y :=
          mul_le_mul heL (Riemann.sum_cell_integral_le (tailF_nonneg hG0 L R)
            (integrable_tailF hint R) hh _ _)
            (Finset.sum_nonneg fun _ _ => setIntegral_nonneg measurableSet_Ico
              fun y _ => tailF_nonneg hG0 L R y) (Real.exp_pos _).le
  have hleft : ∑ ℓ' ∈ s.filter (fun ℓ' : ℤ => h * ℓ' < -R), F (ℓ' * spacing m) ≤
      Real.exp L * ∫ y, tailF G L R y := by
    calc ∑ ℓ' ∈ s.filter (fun ℓ' : ℤ => h * ℓ' < -R), F (ℓ' * spacing m)
        ≤ ∑ ℓ' ∈ s.filter (fun ℓ' : ℤ => h * ℓ' < -R), Real.exp (L * h) *
            ∫ y in Ico (h * ℓ' + 0) (h * ℓ' + 0 + h), tailF G L R y := by
          refine Finset.sum_le_sum fun ℓ' hℓ' => ?_
          have h1 := (Finset.mem_filter.1 hℓ').2
          have hy : (ℓ' : ℝ) * spacing m * Real.log K = h * ℓ' := by simp only [h]; ring
          simp only [F]
          have hnot : ¬ |h * ℓ'| ≤ R := by rw [abs_of_neg (by linarith)]; linarith
          rw [hy]; simp only [hnot, ↓reduceIte]
          have := Riemann.left_term_le hL hh hR₀ hGl hG0 hint (a := h * ℓ') (by linarith)
          rw [add_zero]
          rw [setIntegral_congr_fun measurableSet_Ico (g := fun y => G y * Real.exp (L * |y|))
            fun y hy => by
              unfold tailF
              rw [indicator_of_mem (by
                simp only [mem_ofPred_eq]
                rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2])]]
          calc spacing m * Real.log K * G (h * ℓ') * Real.exp (L * |h * ℓ'|)
              = h * (G (h * ℓ') * Real.exp (L * |h * ℓ'|)) := by simp only [h]; ring
            _ ≤ _ := this
      _ = Real.exp (L * h) * ∑ ℓ' ∈ s.filter (fun ℓ' : ℤ => h * ℓ' < -R),
            ∫ y in Ico (h * ℓ' + 0) (h * ℓ' + 0 + h), tailF G L R y :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp L * ∫ y, tailF G L R y :=
          mul_le_mul heL (Riemann.sum_cell_integral_le (tailF_nonneg hG0 L R)
            (integrable_tailF hint R) hh _ _)
            (Finset.sum_nonneg fun _ _ => setIntegral_nonneg measurableSet_Ico
              fun y _ => tailF_nonneg hG0 L R y) (Real.exp_pos _).le
  -- The middle part vanishes.
  have hmid : ∑ ℓ' ∈ (s.filter (fun ℓ' : ℤ => ¬ R < h * ℓ')).filter
      (fun ℓ' : ℤ => ¬ h * ℓ' < -R), F (ℓ' * spacing m) = 0 := by
    refine Finset.sum_eq_zero fun ℓ' hℓ' => ?_
    have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hℓ').1).2
    have h2 := (Finset.mem_filter.1 hℓ').2
    push Not at h1 h2
    have hy : (ℓ' : ℝ) * spacing m * Real.log K = h * ℓ' := by simp only [h]; ring
    simp only [F]
    have hyes : |h * ℓ'| ≤ R := abs_le.2 ⟨h2, h1⟩
    rw [hy]; simp only [hyes, ↓reduceIte]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun ℓ' : ℤ => R < h * ℓ'),
    ← Finset.sum_filter_add_sum_filter_not (s.filter (fun ℓ' : ℤ => ¬ R < h * ℓ'))
      (fun ℓ' : ℤ => h * ℓ' < -R), hmid, add_zero]
  have hsub : (s.filter (fun ℓ' : ℤ => ¬ R < h * ℓ')).filter (fun ℓ' : ℤ => h * ℓ' < -R) ⊆
      s.filter (fun ℓ' : ℤ => h * ℓ' < -R) := fun ℓ' hℓ' =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hℓ').1).1,
      (Finset.mem_filter.1 hℓ').2⟩
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ' _ _ => hF0 (ℓ' * spacing m)
  linarith

end TailSum

end WantedExt.Biology.HamiltonJacobiLimitWanted
