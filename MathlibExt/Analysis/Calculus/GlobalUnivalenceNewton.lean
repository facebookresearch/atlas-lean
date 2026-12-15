/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.GlobalUnivalence
public import MathlibExt.Analysis.Convex.BrouwerFixedPoint

/-!
# A Newton-type local existence lemma via Brouwer's fixed point theorem

If `g` is differentiable throughout an open set containing `a`, `g a = 0`, and `g`'s Jacobian at
`a` is invertible, then for a small enough radius (at most any prescribed bound), small enough
perturbations `x ↦ g x + e • x` have a genuine zero near `a`. The Newton map
`φ(x) = x - (jacobianMatrix g a)⁻¹ (g x + e • x)` maps a small closed ball around `a` into
itself; `φ`'s fixed point, given by the repo's own Brouwer fixed point theorem
(`MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint`, for any finite-dimensional
real normed space, so no bridge is needed to apply it to a closed ball in `Fin n → ℝ`), is
exactly a zero of the perturbed map. This replaces the degree argument in the proof of
Proposition 1 of C. Soulé, *Graphic requirements for multistationarity*
(arXiv:q-bio/0403033v1, §3.3, p. 11).

## Main results

* `exists_zero_near_of_nondegenerate`: the Newton-type local existence lemma.

## References

* C. Soulé, *Graphic requirements for multistationarity*, arXiv:q-bio/0403033v1, §3.2–3.3
  (pp. 10–11), Proposition 1.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace MetaMathlibExt

/-- **Zeros of $g(x) + e\,x$ near a nondegenerate zero of $g$.** Let $\Omega \subseteq
\mathbb{R}^n$ be open, let $g : \mathbb{R}^n \to \mathbb{R}^n$ be differentiable at every point
of $\Omega$, and let $a \in \Omega$ with $g(a) = 0$ and an invertible Jacobian of $g$ at $a$.
For every $r_{\max} > 0$ there are $r \in (0, r_{\max}]$ and $\varepsilon_0 > 0$ such that the
closed sup-norm ball $\bar B(a, r)$ lies in $\Omega$ and, for every real $e$ with
$|e| \le \varepsilon_0$, the map $x \mapsto g(x) + e\,x$ has a zero in $\bar B(a, r)$.

Source: derived here, by Brouwer's fixed point theorem for
$x \mapsto x - J_g(a)^{-1}(g(x) + e\,x)$; C. Soulé, arXiv:q-bio/0403033v1, Proposition 1
(§3.2–3.3, pp. 10–11), argues by degree instead. -/
theorem exists_zero_near_of_nondegenerate {n : ℕ} {g : (Fin n → ℝ) → Fin n → ℝ} {a : Fin n → ℝ}
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (ha_mem : a ∈ Ω)
    (hg_diff : ∀ x ∈ Ω, DifferentiableAt ℝ g x) (hga0 : g a = 0)
    (hdet : IsUnit (jacobianMatrix g a).det) (rmax : ℝ) (hrmax : 0 < rmax) :
    ∃ r ∈ Set.Ioc (0:ℝ) rmax, ∃ eps0 > 0, Metric.closedBall a r ⊆ Ω ∧
      ∀ e : ℝ, |e| ≤ eps0 → ∃ x ∈ Metric.closedBall a r, g x + e • x = 0 := by
  classical
  have hga : DifferentiableAt ℝ g a := hg_diff a ha_mem
  set M : Matrix (Fin n) (Fin n) ℝ := (jacobianMatrix g a)⁻¹ with hM_def
  set ML : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.mulVecLin M).toContinuousLinearMap with hML_def
  set C : ℝ := ‖ML‖ with hC_def
  have hC_nonneg : 0 ≤ C := norm_nonneg _
  have hC : ∀ v : Fin n → ℝ, ‖M.mulVec v‖ ≤ C * ‖v‖ := by
    intro v
    have h := ML.le_opNorm v
    simpa [hML_def, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] using h
  set C' : ℝ := C + 1 with hC'_def
  have hC'_pos : 0 < C' := by positivity
  have hga' : HasFDerivAt g (fderiv ℝ g a) a := hga.hasFDerivAt
  have hlitO := hga'.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlitO
  obtain ⟨δ1, hδ1_pos, hδ1⟩ :=
    Metric.eventually_nhds_iff.mp (hlitO (show (0:ℝ) < 1 / (4 * C') by positivity))
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.isOpen_iff.mp hΩ_open a ha_mem
  set r : ℝ := min (min δ1 δ2) rmax / 2 with hr_def
  have hr_pos : 0 < r := by positivity
  have hr_le_rmax : r ≤ rmax := by
    have : min (min δ1 δ2) rmax ≤ rmax := min_le_right _ _
    linarith
  have hr_lt_δ1 : r < δ1 := by
    have h1 : min (min δ1 δ2) rmax ≤ δ1 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hr_lt_δ2 : r < δ2 := by
    have h1 : min (min δ1 δ2) rmax ≤ δ2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hball_sub : Metric.closedBall a r ⊆ Ω := by
    intro x hx
    apply hδ2
    exact lt_of_le_of_lt hx hr_lt_δ2
  refine ⟨r, ⟨hr_pos, hr_le_rmax⟩, ?_⟩
  set eps0 : ℝ := r / (4 * C' * (‖a‖ + r + 1)) with heps0_def
  have hanorm_pos : 0 < ‖a‖ + r + 1 := by positivity
  have heps0_pos : 0 < eps0 := by positivity
  refine ⟨eps0, heps0_pos, hball_sub, fun e he => ?_⟩
  set phi : (Fin n → ℝ) → (Fin n → ℝ) := fun x => x - M.mulVec (g x + e • x) with hphi_def
  have hg_cont : ContinuousOn g (Metric.closedBall a r) :=
    fun x hx => (hg_diff x (hball_sub hx)).continuousAt.continuousWithinAt
  have hphi_cont : ContinuousOn phi (Metric.closedBall a r) := by
    apply ContinuousOn.sub continuousOn_id
    apply Continuous.comp_continuousOn' M.mulVecLin.toContinuousLinearMap.continuous
    exact hg_cont.add ((continuous_const_smul e).continuousOn)
  have hphi_maps : Set.MapsTo phi (Metric.closedBall a r) (Metric.closedBall a r) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hxa_le : ‖x - a‖ ≤ r := by
      rwa [Metric.mem_closedBall, dist_eq_norm] at hx
    have hrem : ‖g x - (jacobianMatrix g a).mulVec (x - a)‖ ≤ (1 / (4 * C')) * ‖x - a‖ := by
      have hdist : dist x a < δ1 := by
        rw [dist_eq_norm]; exact lt_of_le_of_lt hxa_le hr_lt_δ1
      have hb := hδ1 hdist
      rwa [show (fderiv ℝ g a) (x - a) = (jacobianMatrix g a).mulVec (x - a) from
        (jacobianMatrix_mulVec_eq_fderiv g a hga (x - a)).symm, hga0, sub_zero] at hb
    have hMJ : ∀ v : Fin n → ℝ, M.mulVec ((jacobianMatrix g a).mulVec v) = v := by
      intro v
      rw [Matrix.mulVec_mulVec, hM_def, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hgx_eq : g x = (jacobianMatrix g a).mulVec (x - a) +
        (g x - (jacobianMatrix g a).mulVec (x - a)) := by ring
    have hphix_eq : phi x - a =
        -(M.mulVec (g x - (jacobianMatrix g a).mulVec (x - a))) - e • M.mulVec x := by
      rw [hphi_def]
      simp only
      rw [hgx_eq, show M.mulVec ((jacobianMatrix g a).mulVec (x - a) +
          (g x - (jacobianMatrix g a).mulVec (x - a)) + e • x) =
          M.mulVec ((jacobianMatrix g a).mulVec (x - a)) +
          M.mulVec (g x - (jacobianMatrix g a).mulVec (x - a)) + M.mulVec (e • x) from by
        rw [← Matrix.mulVec_add, ← Matrix.mulVec_add]]
      rw [hMJ, Matrix.mulVec_smul]
      abel
    rw [hphix_eq]
    have hnorm1 : ‖M.mulVec (g x - (jacobianMatrix g a).mulVec (x - a))‖ ≤
        C * ((1/(4*C')) * r) := by
      calc ‖M.mulVec (g x - (jacobianMatrix g a).mulVec (x - a))‖
          ≤ C * ‖g x - (jacobianMatrix g a).mulVec (x - a)‖ := hC _
        _ ≤ C * ((1/(4*C')) * ‖x - a‖) := by
            apply mul_le_mul_of_nonneg_left hrem hC_nonneg
        _ ≤ C * ((1/(4*C')) * r) := by
            apply mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hxa_le (by positivity)) hC_nonneg
    have hnorm2 : ‖e • M.mulVec x‖ ≤ eps0 * (C * (‖a‖ + r)) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hMx : ‖M.mulVec x‖ ≤ C * (‖a‖ + r) := by
        calc ‖M.mulVec x‖ ≤ C * ‖x‖ := hC x
          _ ≤ C * (‖a‖ + r) := by
              apply mul_le_mul_of_nonneg_left _ hC_nonneg
              calc ‖x‖ ≤ ‖a‖ + ‖x - a‖ := by
                    have := norm_add_le a (x - a)
                    simpa using this
                _ ≤ ‖a‖ + r := by linarith
      calc |e| * ‖M.mulVec x‖ ≤ eps0 * ‖M.mulVec x‖ :=
            mul_le_mul_of_nonneg_right he (norm_nonneg _)
        _ ≤ eps0 * (C * (‖a‖ + r)) := mul_le_mul_of_nonneg_left hMx (le_of_lt heps0_pos)
    calc ‖-(M.mulVec (g x - (jacobianMatrix g a).mulVec (x - a))) - e • M.mulVec x‖
        ≤ ‖M.mulVec (g x - (jacobianMatrix g a).mulVec (x - a))‖ + ‖e • M.mulVec x‖ := by
          rw [show -(M.mulVec (g x - (jacobianMatrix g a).mulVec (x - a))) - e • M.mulVec x =
              -(M.mulVec (g x - (jacobianMatrix g a).mulVec (x - a)) + e • M.mulVec x) by abel,
            norm_neg]
          exact norm_add_le _ _
      _ ≤ C * ((1/(4*C')) * r) + eps0 * (C * (‖a‖ + r)) := add_le_add hnorm1 hnorm2
      _ ≤ r / 4 + r / 4 := by
          have h1 : C * ((1/(4*C')) * r) ≤ r / 4 := by
            rw [show C * (1/(4*C') * r) = C * r / (4 * C') by ring,
              div_le_iff₀ (by positivity : (0:ℝ) < 4 * C')]
            nlinarith [hC'_def]
          have h2 : eps0 * (C * (‖a‖ + r)) ≤ r / 4 := by
            rw [heps0_def, show r / (4 * C' * (‖a‖ + r + 1)) * (C * (‖a‖ + r)) =
                r * (C * (‖a‖+r)) / (4 * (C' * (‖a‖+r+1))) by ring,
              div_le_div_iff₀ (by positivity) (by norm_num)]
            have h3 : C ≤ C' := by rw [hC'_def]; linarith
            have h4 : ‖a‖ + r ≤ ‖a‖ + r + 1 := by linarith
            nlinarith [mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ ‖a‖+r by positivity),
              mul_le_mul_of_nonneg_left h4 (le_of_lt hC'_pos)]
          linarith
      _ = r / 2 := by ring
      _ ≤ r := by linarith
  obtain ⟨x, hx, hfix⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (isCompact_closedBall a r) (convex_closedBall a r) ⟨a, Metric.mem_closedBall_self hr_pos.le⟩
    hphi_cont hphi_maps
  refine ⟨x, hx, ?_⟩
  have heq : M.mulVec (g x + e • x) = 0 := by
    have := hfix
    rw [hphi_def] at this
    simp only at this
    exact sub_eq_self.mp this
  have hMinj : Function.Injective M.mulVec := by
    have hMdet : IsUnit M.det := by
      rw [hM_def, Matrix.isUnit_nonsing_inv_det_iff]
      exact hdet
    exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr hMdet)
  apply hMinj
  rw [heq, Matrix.mulVec_zero]

end MetaMathlibExt
