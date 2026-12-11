/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Trigonometric approximation on a closed period interval

Matching endpoint values allow a function to descend to the circle. In the general case, subtract
an affine correction to make the endpoints agree. The optimal error threshold is exactly half the
distance between the endpoint values.
-/

public section

open Set Metric Complex AddCircle
open scoped Real

namespace Real

private theorem harmonic_eval (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle (2 * π)) = Complex.exp (I * k * x) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero]

private theorem endpoint_coe : ((π : ℝ) : AddCircle (2 * π)) = ((-π : ℝ) : AddCircle (2 * π)) := by
  simpa only [show -π + 2 * π = π by ring] using coe_add_period (2 * π) (-π)

/-- **Uniform trigonometric approximation for matching endpoint values.**
Let $f:[-\pi,\pi]\to\mathbb C$ be continuous, with $f(-\pi)=f(\pi)$. For every $\varepsilon>0$
there are an integer cutoff $N\ge0$ and complex coefficients $c_k$ such that
$|f(x)-\sum_{k=-N}^N c_ke^{ikx}|<\varepsilon$ on the whole closed interval.

Source: Posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7, Exercise 11.7.8,
p. 190. -/
theorem exists_trigonometric_approx_of_endpoints_eq {f : ℝ → ℂ} (hf : ContinuousOn f (Icc (-π) π))
    (he : f (-π) = f π) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℤ → ℂ), ∀ x ∈ Icc (-π) π,
      ‖f x - ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (I * k * x)‖ < ε := by
  classical
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hend : -π + 2 * π = π := by ring
  let F : C(AddCircle (2 * π), ℂ) := ⟨liftIco (2 * π) (-π) f,
    liftIco_continuous (by simpa [hend] using he) (by simpa [hend] using hf)⟩
  have hF {x : ℝ} (hx : x ∈ Icc (-π) π) : F (x : AddCircle (2 * π)) = f x := by
    rcases hx.2.eq_or_lt with rfl | hlt
    · rw [endpoint_coe, ← he]
      exact liftIco_coe_apply ⟨le_rfl, by rw [hend]; exact neg_lt_self pi_pos⟩
    · exact liftIco_coe_apply ⟨hx.1, by rwa [hend]⟩
  let V := Submodule.span ℂ (range (fourier (T := 2 * π)))
  have hcl : F ∈ closure (V : Set C(AddCircle (2 * π), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, show V.topologicalClosure = ⊤ from
      span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨P, hP, hdist⟩ := Metric.mem_closure_iff.mp hcl ε hε
  obtain ⟨c, hsum⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP
  let N := c.support.sup Int.natAbs
  have hsub : c.support ⊆ Finset.Icc (-(N : ℤ)) N := by
    intro k hk
    have ha : k.natAbs ≤ N := Finset.le_sup hk
    exact Finset.mem_Icc.mpr (by omega)
  refine ⟨N, c, fun x hx => ?_⟩
  have heval : P (x : AddCircle (2 * π)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (I * k * x) := by
    rw [← hsum, Finsupp.sum, ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, harmonic_eval]
    exact Finset.sum_subset hsub (fun k _ hk => by simp [Finsupp.notMem_support_iff.mp hk])
  have h := (ContinuousMap.dist_apply_le_dist (f := F) (g := P) (x : AddCircle (2 * π))).trans_lt
    (by simpa only [dist_comm F P] using hdist : dist F P < ε)
  rwa [dist_eq_norm, hF hx, heval] at h

/-- **Sharp error threshold for trigonometric approximation with an endpoint mismatch.**
For continuous $f:[-\pi,\pi]\to\mathbb C$, a finite trigonometric polynomial has pointwise error
strictly below $E$ throughout the closed interval if and only if
$E>|f(\pi)-f(-\pi)|/2$. This concerns strict tolerances and does not assert attainment at equality.

Source: Arbitrarily accurate approximation for matching endpoints is posed as an exercise in
Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.8, p. 190. The nonzero-mismatch threshold is derived here. -/
theorem exists_trigonometric_approx_iff_half_endpoint_gap_lt {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-π) π)) (E : ℝ) :
    (∃ (N : ℕ) (c : ℤ → ℂ), ∀ x ∈ Icc (-π) π,
      ‖f x - ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (I * k * x)‖ < E) ↔
      ‖f π - f (-π)‖ / 2 < E := by
  constructor
  · rintro ⟨N, c, hp⟩
    let P (x : ℝ) := ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (I * k * x)
    have hP : P π = P (-π) := by simp only [P, ← harmonic_eval, endpoint_coe]
    have ha : dist (f (-π)) (P (-π)) < E := by
      rw [dist_eq_norm]
      exact hp _ (left_mem_Icc.mpr (neg_le_self pi_pos.le))
    have hb : dist (f π) (P π) < E := by
      rw [dist_eq_norm]
      exact hp _ (right_mem_Icc.mpr (neg_le_self pi_pos.le))
    have ht := dist_triangle (f π) (P π) (f (-π))
    rw [hP, dist_comm (P (-π)) (f (-π))] at ht
    rw [hP] at hb
    rw [← dist_eq_norm]
    linarith
  · intro hE
    let d := (f π - f (-π)) / 2
    let g (x : ℝ) := f x - ((x / π : ℝ) : ℂ) * d
    have hd : ‖d‖ = ‖f π - f (-π)‖ / 2 := by simp [d]
    have hg : ContinuousOn g (Icc (-π) π) := hf.sub (by fun_prop)
    have hmatch : g (-π) = g π := by simp [g, d, pi_ne_zero]; ring
    obtain ⟨N, c, hc⟩ := exists_trigonometric_approx_of_endpoints_eq hg hmatch
      (sub_pos.mpr (hd ▸ hE) : 0 < E - ‖d‖)
    refine ⟨N, c, fun x hx => ?_⟩
    have hfg : ‖f x - g x‖ ≤ ‖d‖ := by
      rw [show f x - g x = ((x / π : ℝ) : ℂ) * d by dsimp [g]; ring, norm_mul, norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos pi_pos]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one pi_pos).mpr (abs_le.mpr hx))
    exact (norm_sub_le_norm_sub_add_norm_sub (f x) (g x) _).trans_lt (by linarith [hc x hx])

end Real
