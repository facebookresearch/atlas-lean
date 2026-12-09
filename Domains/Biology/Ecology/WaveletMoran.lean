/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith


/-!
# Wavelet Moran relation and synchrony attribution

Finite complex wavelet arrays, their mean fields, powers, coherence, and driver interactions.
The relation uses vanishing cross moments at every pair of locations and spatially
orthogonal residual noise. It also describes normalized rescaling and phase ensembles.

Source: L. W. Sheppard, E. J. Defriez, P. C. Reid and D. C. Reuman, "Synchrony is more than
its top-down and climatic parts: interacting Moran effects on phytoplankton in British
seas", PLoS Computational Biology 15 (2019), e1006744, Methods Eq. 2, Appendix S14 theorem 1,
Appendix S17 theorem 2, and Results Figs. 1 and 3,
https://doi.org/10.1371/journal.pcbi.1006744.
-/

@[expose] public section

namespace WantedExt.Biology.WaveletMoranWanted

open scoped BigOperators

/-- Spatial wavelet mean field at one fixed timescale. -/
noncomputable def meanField {N T : ℕ} (w : Fin N → Fin T → ℂ) (t : Fin T) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n, w n t

/-- Time-averaged squared magnitude of the spatial mean field. -/
noncomputable def synchrony {N T : ℕ} (w : Fin N → Fin T → ℂ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t, Complex.normSq (meanField w t)

/-- Time-averaged complex cross moment, linear in the first argument. -/
noncomputable def timeCross {T : ℕ} (u v : Fin T → ℂ) : ℂ :=
  (T : ℂ)⁻¹ * ∑ t, u t * star (v t)

/-- Power averaged over locations and times; normalized transforms have power one. -/
noncomputable def power {N T : ℕ} (w : Fin N → Fin T → ℂ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n, (T : ℝ)⁻¹ * ∑ t, Complex.normSq (w n t)

/-- The spatial coherence of `u` and `v`: the location average $\frac1N\sum_n$ of the time cross
moments `timeCross (u n) (v n)`, divided by $\sqrt{\mathrm{power}\,u \cdot \mathrm{power}\,v}$;
it is $0$ when either power is $0$. -/
noncomputable def spatialCoherence {N T : ℕ} (u v : Fin N → Fin T → ℂ) : ℂ :=
  ((N : ℂ)⁻¹ * ∑ n, timeCross (u n) (v n)) /
    (Real.sqrt (power u * power v) : ℂ)

/-- The driver model $c \sum_k \beta_k\, w_{k,n}(t)$: the combination of the driver transforms `w k`
with complex coefficients `β k`, times the common real factor `c`. -/
noncomputable def driverModel {N T K : ℕ} (w : Fin K → Fin N → Fin T → ℂ)
    (β : Fin K → ℂ) (c : ℝ) (n : Fin N) (t : Fin T) : ℂ :=
  (c : ℂ) * ∑ k, β k * w k n t

/-- The synchrony attributable to the drivers: the synchrony of `model` times the squared magnitude
of the spatial coherence of `response` with `model`. -/
noncomputable def attributableSynchrony {N T : ℕ} (response model : Fin N → Fin T → ℂ) : ℝ :=
  synchrony model * Complex.normSq (spatialCoherence response model)

/-- `attributableSynchrony response model` divided by `synchrony response`; it is $0$ when the
response synchrony is $0$. -/
noncomputable def explainedFraction {N T : ℕ} (response model : Fin N → Fin T → ℂ) : ℝ :=
  attributableSynchrony response model / synchrony response

/-- The time average
`(T : ℝ)⁻¹ * ∑ t, (β k * meanField (w k) t * star (β l * meanField (w l) t)).re`
of the real part of the `k`-th driver's mean field times the conjugate of the `l`-th, each weighted
by its full complex coefficient. It is defined for every ordered pair, including `k = l`; its sum
over the pairs with `k ≠ l` gives the interaction terms. -/
noncomputable def interaction {N T K : ℕ} (w : Fin K → Fin N → Fin T → ℂ)
    (β : Fin K → ℂ) (k l : Fin K) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t,
    (β k * star (β l) * meanField (w k) t * star (meanField (w l) t)).re

private lemma cross_add_left {T : ℕ} (u v r : Fin T → ℂ) :
    timeCross (fun t => u t + v t) r = timeCross u r + timeCross v r := by
  simp [timeCross, add_mul, Finset.sum_add_distrib, mul_add]

private lemma cross_mul_left {T : ℕ} (a : ℂ) (u v : Fin T → ℂ) :
    timeCross (fun t => a * u t) v = a * timeCross u v := by
  simp only [timeCross, mul_assoc, ← Finset.mul_sum]
  ring

private lemma cross_symm {T : ℕ} (u v : Fin T → ℂ) :
    timeCross v u = star (timeCross u v) := by
  simp [timeCross, star_mul, star_sum, mul_comm]

private lemma cross_add_right {T : ℕ} (u v r : Fin T → ℂ) :
    timeCross u (fun t => v t + r t) = timeCross u v + timeCross u r := by
  simp [timeCross, star_add, mul_add, Finset.sum_add_distrib]

private lemma cross_mul_right {T : ℕ} (a : ℂ) (u v : Fin T → ℂ) :
    timeCross u (fun t => a * v t) = star a * timeCross u v := by
  rw [cross_symm (fun t => a * v t) u, cross_mul_left]
  simp only [star_mul, ← cross_symm v u, mul_comm]

private lemma cross_self {T : ℕ} (u : Fin T → ℂ) :
    timeCross u u = (((T : ℝ)⁻¹ * ∑ t, Complex.normSq (u t) : ℝ) : ℂ) := by
  simp [timeCross, Complex.mul_conj]

private lemma mean_add {N T : ℕ} (u v : Fin N → Fin T → ℂ) (t : Fin T) :
    meanField (fun n t => u n t + v n t) t = meanField u t + meanField v t := by
  simp [meanField, Finset.sum_add_distrib, mul_add]

private lemma mean_mul {N T : ℕ} (a : ℂ) (u : Fin N → Fin T → ℂ) (t : Fin T) :
    meanField (fun n t => a * u n t) t = a * meanField u t := by
  simp only [meanField, ← Finset.mul_sum]
  ring

private lemma cross_sum_left {T L : ℕ} (u : Fin L → Fin T → ℂ) (v : Fin T → ℂ) :
    timeCross (fun t => ∑ i, u i t) v = ∑ i, timeCross (u i) v := by
  simp only [timeCross, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma cross_sum_right {T L : ℕ} (u : Fin T → ℂ) (v : Fin L → Fin T → ℂ) :
    timeCross u (fun t => ∑ i, v i t) = ∑ i, timeCross u (v i) := by
  rw [cross_symm (fun t => ∑ i, v i t) u, cross_sum_left, star_sum]
  simp only [← cross_symm (v _) u]

private lemma cross_mean {N T : ℕ} (u v : Fin N → Fin T → ℂ) :
    timeCross (meanField u) (meanField v) =
      (N : ℂ)⁻¹ ^ 2 * ∑ n, ∑ m, timeCross (u n) (v m) := by
  unfold meanField
  rw [cross_mul_left, cross_mul_right, cross_sum_left]
  simp only [cross_sum_right, star_inv₀, star_natCast]
  ring

private lemma mean_orthogonal {N T : ℕ} (u v : Fin N → Fin T → ℂ)
    (h : ∀ n m, timeCross (u n) (v m) = 0) :
    timeCross (meanField u) (meanField v) = 0 := by
  simp [cross_mean, h]

private lemma cross_quadratic {T : ℕ} (a : ℂ) (u v r : Fin T → ℂ)
    (huv : timeCross u v = 0) (hur : timeCross u r = 0)
    (hvr : timeCross v r = 0) :
    timeCross (fun t => a * u t + v t + r t) (fun t => a * u t + v t + r t) =
      (Complex.normSq a : ℂ) * timeCross u u + timeCross v v + timeCross r r := by
  have hvu : timeCross v u = 0 := by simp [cross_symm u v, huv]
  have hru : timeCross r u = 0 := by simp [cross_symm u r, hur]
  have hrv : timeCross r v = 0 := by simp [cross_symm v r, hvr]
  simp only [cross_add_left, cross_add_right, cross_mul_left, cross_mul_right,
    huv, hur, hvr, hvu, hru, hrv, mul_zero, zero_add, add_zero]
  rw [← mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]

private lemma energy_quadratic {T : ℕ} (a : ℂ) (u v r : Fin T → ℂ)
    (huv : timeCross u v = 0) (hur : timeCross u r = 0)
    (hvr : timeCross v r = 0) :
    (T : ℝ)⁻¹ * ∑ t, Complex.normSq (a * u t + v t + r t) =
      Complex.normSq a * ((T : ℝ)⁻¹ * ∑ t, Complex.normSq (u t)) +
        (T : ℝ)⁻¹ * ∑ t, Complex.normSq (v t) +
        (T : ℝ)⁻¹ * ∑ t, Complex.normSq (r t) := by
  have h := congrArg Complex.re (cross_quadratic a u v r huv hur hvr)
  simpa only [cross_self, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_re] using h

private lemma power_nonneg {N T : ℕ} (u : Fin N → Fin T → ℂ) : 0 ≤ power u := by
  unfold power
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun n _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
      (Finset.sum_nonneg fun t _ => Complex.normSq_nonneg (u n t)))

private lemma synchrony_nonneg {N T : ℕ} (u : Fin N → Fin T → ℂ) :
    0 ≤ synchrony u := by
  unfold synchrony
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ => Complex.normSq_nonneg (meanField u t))

private lemma power_quadratic {N T : ℕ} (a : ℂ) (u v r : Fin N → Fin T → ℂ)
    (huv : ∀ n m, timeCross (u n) (v m) = 0)
    (hur : ∀ n m, timeCross (u n) (r m) = 0)
    (hvr : ∀ n m, timeCross (v n) (r m) = 0) :
    power (fun n t => a * u n t + v n t + r n t) =
      Complex.normSq a * power u + power v + power r := by
  simp only [power, energy_quadratic a _ _ _ (huv _ _) (hur _ _) (hvr _ _),
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma synchrony_quadratic {N T : ℕ} (a : ℂ) (u v r : Fin N → Fin T → ℂ)
    (huv : ∀ n m, timeCross (u n) (v m) = 0)
    (hur : ∀ n m, timeCross (u n) (r m) = 0)
    (hvr : ∀ n m, timeCross (v n) (r m) = 0) :
    synchrony (fun n t => a * u n t + v n t + r n t) =
      Complex.normSq a * synchrony u + synchrony v + synchrony r := by
  simp only [synchrony, mean_add, mean_mul]
  exact energy_quadratic a _ _ _ (mean_orthogonal u v huv)
    (mean_orthogonal u r hur) (mean_orthogonal v r hvr)

private lemma noise_synchrony {N T : ℕ} (r : Fin N → Fin T → ℂ)
    (h : ∀ n m, n ≠ m → timeCross (r n) (r m) = 0) :
    synchrony r = power r / (N : ℝ) := by
  have hd : ∀ n, ∑ m, timeCross (r n) (r m) = timeCross (r n) (r n) := by
    intro n
    apply Finset.sum_eq_single n
    · intro m _ hmn
      exact h n m (Ne.symm hmn)
    · simp
  have he := congrArg Complex.re (cross_mean r r)
  simp only [hd, cross_self] at he
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re] at he
  unfold synchrony power
  rw [he]
  ring

private lemma coherence_coefficient {N T : ℕ} (a : ℂ) (u v r : Fin N → Fin T → ℂ)
    (hp : power u = 1) (hr : power (fun n t => a * u n t + v n t + r n t) = 1)
    (huv : ∀ n m, timeCross (u n) (v m) = 0)
    (hur : ∀ n m, timeCross (u n) (r m) = 0) :
    spatialCoherence (fun n t => a * u n t + v n t + r n t) u = a := by
  have hvu : ∀ n, timeCross (v n) (u n) = 0 := by
    intro n
    simp [cross_symm (u n) (v n), huv]
  have hru : ∀ n, timeCross (r n) (u n) = 0 := by
    intro n
    simp [cross_symm (u n) (r n), hur]
  simp only [spatialCoherence, hr, hp, mul_one, Real.sqrt_one, Complex.ofReal_one,
    div_one, cross_add_left, cross_mul_left, hvu, hru, add_zero, cross_self,
    ← Finset.mul_sum]
  rw [mul_left_comm _ a]
  have he : (N : ℂ)⁻¹ * ∑ n,
      (((T : ℝ)⁻¹ * ∑ t, Complex.normSq (u n t) : ℝ) : ℂ) = (power u : ℂ) := by
    simp [power]
  rw [he, hp, Complex.ofReal_one, mul_one]

private lemma mean_sum {N T K : ℕ} (u : Fin K → Fin N → Fin T → ℂ) (t : Fin T) :
    meanField (fun n t => ∑ k, u k n t) t = ∑ k, meanField (u k) t := by
  unfold meanField
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma mean_model {N T K : ℕ} (w : Fin K → Fin N → Fin T → ℂ)
    (β : Fin K → ℂ) (c : ℝ) (t : Fin T) :
    meanField (driverModel w β c) t = (c : ℂ) * ∑ k, β k * meanField (w k) t := by
  unfold driverModel
  simp only [mean_mul, mean_sum]

private lemma synchrony_mul {N T : ℕ} (a : ℂ) (u : Fin N → Fin T → ℂ) :
    synchrony (fun n t => a * u n t) = Complex.normSq a * synchrony u := by
  simp only [synchrony, mean_mul, Complex.normSq_mul, ← Finset.mul_sum]
  ring

private lemma power_mul {N T : ℕ} (a : ℂ) (u : Fin N → Fin T → ℂ) :
    power (fun n t => a * u n t) = Complex.normSq a * power u := by
  simp only [power, Complex.normSq_mul, ← Finset.mul_sum]
  ring

private lemma interaction_cross {N T K : ℕ} (w : Fin K → Fin N → Fin T → ℂ)
    (β : Fin K → ℂ) (k l : Fin K) :
    interaction w β k l =
      (timeCross (fun t => β k * meanField (w k) t)
        (fun t => β l * meanField (w l) t)).re := by
  have he : ∀ t, β k * star (β l) * meanField (w k) t * star (meanField (w l) t) =
      (β k * meanField (w k) t) * star (β l * meanField (w l) t) := by
    intro t
    rw [star_mul]
    ring
  unfold interaction
  simp_rw [he]
  simp only [timeCross, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  simp

private lemma model_expansion {N T K : ℕ} (w : Fin K → Fin N → Fin T → ℂ)
    (β : Fin K → ℂ) (c : ℝ) :
    synchrony (driverModel w β c) = c ^ 2 *
      ((∑ k, Complex.normSq (β k) * synchrony (w k)) +
        ∑ k, ∑ l ∈ Finset.univ.erase k, interaction w β k l) := by
  classical
  have hd : ∀ k, interaction w β k k = Complex.normSq (β k) * synchrony (w k) := by
    intro k
    rw [interaction_cross, cross_mul_left, cross_mul_right, cross_self]
    rw [← mul_assoc, mul_comm (β k), Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self]
    simp [synchrony]
  have hs : (∑ k, ∑ l, interaction w β k l) =
      (∑ k, Complex.normSq (β k) * synchrony (w k)) +
        ∑ k, ∑ l ∈ Finset.univ.erase k, interaction w β k l := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← hd, Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hec : timeCross (fun t => ∑ k, β k * meanField (w k) t)
      (fun t => ∑ k, β k * meanField (w k) t) =
      ∑ k, ∑ l, timeCross (fun t => β k * meanField (w k) t)
        (fun t => β l * meanField (w l) t) := by
    rw [cross_sum_left]
    simp only [cross_sum_right]
  have he := congrArg Complex.re hec
  simp only [Complex.re_sum, ← interaction_cross] at he
  rw [← hs]
  simp only [synchrony, mean_model, Complex.normSq_mul, Complex.normSq_ofReal]
  rw [← Finset.mul_sum]
  have hc : (T : ℝ)⁻¹ * ∑ t, Complex.normSq (∑ k, β k * meanField (w k) t) =
      ∑ k, ∑ l, interaction w β k l := by
    simpa only [cross_self, Complex.ofReal_re] using he
  rw [← hc]
  ring

private lemma model_rescale {N T K : ℕ} (w : Fin K → Fin N → Fin T → ℂ)
    (β : Fin K → ℂ) (c : ℝ) (z : ℂ) (n : Fin N) (t : Fin T) :
    driverModel w (fun k => z * β k) (c / ‖z‖) n t =
      (z / (‖z‖ : ℂ)) * driverModel w β c n t := by
  simp only [driverModel, Complex.ofReal_div, mul_assoc, ← Finset.mul_sum]
  ring

private lemma coherence_mul {N T : ℕ} (u v : Fin N → Fin T → ℂ) (z : ℂ)
    (hz : Complex.normSq z = 1) :
    spatialCoherence u (fun n t => z * v n t) = star z * spatialCoherence u v := by
  simp only [spatialCoherence, power_mul, hz, one_mul, cross_mul_right,
    ← Finset.mul_sum]
  ring

private lemma unit_rescale (z : ℂ) (hz : z ≠ 0) :
    Complex.normSq (z / (‖z‖ : ℂ)) = 1 := by
  rw [Complex.normSq_div, Complex.normSq_ofReal, Complex.norm_mul_self_eq_normSq]
  exact div_self (ne_of_gt (Complex.normSq_pos.mpr hz))

private lemma interaction_aligned {N T K : ℕ} (w : Fin K → Fin N → Fin T → ℂ)
    (β : Fin K → ℂ) (k l : Fin K) (q : Fin T → ℝ)
    (h : ∀ t, β k * meanField (w k) t = (q t : ℂ) * (β l * meanField (w l) t)) :
    interaction w β k l =
      (T : ℝ)⁻¹ * ∑ t, q t * Complex.normSq (β l * meanField (w l) t) := by
  rw [interaction_cross]
  have he : ∀ t, (q t : ℂ) * (β l * meanField (w l) t) *
      star (β l * meanField (w l) t) =
      (q t * Complex.normSq (β l * meanField (w l) t) : ℝ) := by
    intro t
    rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.ofReal_mul]
  simp only [timeCross, h, he]
  simp [← Complex.ofReal_natCast]

private lemma interaction_signs {N T K : ℕ} (hT : 0 < T)
    (w : Fin K → Fin N → Fin T → ℂ) (β : Fin K → ℂ) (k l : Fin K)
    (q : Fin T → ℝ)
    (h : ∀ t, β k * meanField (w k) t = (q t : ℂ) * (β l * meanField (w l) t)) :
    ((∀ t, 0 ≤ q t) → 0 ≤ interaction w β k l)
    ∧ ((∀ t, q t ≤ 0) → interaction w β k l ≤ 0)
    ∧ ((∀ t, 0 ≤ q t) → (∃ t, 0 < q t ∧ β l * meanField (w l) t ≠ 0) →
      0 < interaction w β k l)
    ∧ ((∀ t, q t ≤ 0) → (∃ t, q t < 0 ∧ β l * meanField (w l) t ≠ 0) →
      interaction w β k l < 0) := by
  rw [interaction_aligned w β k l q h]
  have hTi : 0 < (T : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hT)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq
    exact mul_nonneg hTi.le (Finset.sum_nonneg fun t _ =>
      mul_nonneg (hq t) (Complex.normSq_nonneg _))
  · intro hq
    exact mul_nonpos_of_nonneg_of_nonpos hTi.le (Finset.sum_nonpos fun t _ =>
      mul_nonpos_of_nonpos_of_nonneg (hq t) (Complex.normSq_nonneg _))
  · intro hq ht
    apply mul_pos hTi
    apply (Finset.sum_pos_iff_of_nonneg fun t _ =>
      mul_nonneg (hq t) (Complex.normSq_nonneg _)).mpr
    obtain ⟨t, ht, hn⟩ := ht
    exact ⟨t, Finset.mem_univ t, mul_pos ht (Complex.normSq_pos.mpr hn)⟩
  · intro hq ht
    apply mul_neg_of_pos_of_neg hTi
    have he : 0 < ∑ t, -(q t * Complex.normSq (β l * meanField (w l) t)) := by
      apply (Finset.sum_pos_iff_of_nonneg fun t _ => neg_nonneg.mpr
        (mul_nonpos_of_nonpos_of_nonneg (hq t) (Complex.normSq_nonneg _))).mpr
      obtain ⟨t, ht, hn⟩ := ht
      exact ⟨t, Finset.mem_univ t,
        neg_pos.mpr (mul_neg_of_neg_of_pos ht (Complex.normSq_pos.mpr hn))⟩
    simpa only [Finset.sum_neg_distrib, neg_pos] using he

private lemma interaction_coefficient {N T K : ℕ} (w : Fin K → Fin N → Fin T → ℂ)
    (β : Fin K → ℂ) (k l : Fin K) :
    interaction w β k l =
      (β k * star (β l) * timeCross (meanField (w k)) (meanField (w l))).re := by
  rw [interaction_cross, cross_mul_left, cross_mul_right]
  congr 1
  ring

private lemma phase_interaction {N T K Q : ℕ} (w : Fin K → Fin N → Fin T → ℂ)
    (β : Fin K → ℂ) (phase : Fin Q → Fin K → ℂ) (k l : Fin K)
    (h : (Q : ℂ)⁻¹ * ∑ j, phase j k * star (phase j l) = 0) :
    (Q : ℝ)⁻¹ * ∑ j, interaction w (fun k => phase j k * β k) k l = 0 := by
  have he : ∀ j, (phase j k * β k) * star (phase j l * β l) *
      timeCross (meanField (w k)) (meanField (w l)) =
      (phase j k * star (phase j l)) *
        (β k * star (β l) * timeCross (meanField (w k)) (meanField (w l))) := by
    intro j
    rw [star_mul]
    ring
  have hz : (Q : ℂ)⁻¹ * ∑ j, (phase j k * β k) * star (phase j l * β l) *
      timeCross (meanField (w k)) (meanField (w l)) = 0 := by
    simp only [he, ← Finset.sum_mul, ← mul_assoc, h, zero_mul]
  have hr := congrArg Complex.re hz
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
  simpa only [Complex.re_sum, interaction_coefficient, Complex.zero_re] using hr

private lemma phase_ensemble {N T K Q : ℕ} (hQ : 0 < Q)
    (w : Fin K → Fin N → Fin T → ℂ) (β : Fin K → ℂ) (c : ℝ)
    (phase : Fin Q → Fin K → ℂ) (hu : ∀ j k, ‖phase j k‖ = 1)
    (ho : ∀ k l, k ≠ l → (Q : ℂ)⁻¹ * ∑ j, phase j k * star (phase j l) = 0) :
    (∀ k l, k ≠ l → (Q : ℝ)⁻¹ *
      ∑ j, interaction w (fun k => phase j k * β k) k l = 0)
    ∧ (Q : ℝ)⁻¹ * ∑ j, synchrony (driverModel w (fun k => phase j k * β k) c) =
      c ^ 2 * ∑ k, Complex.normSq (β k) * synchrony (w k) := by
  classical
  have hi : ∀ k l, k ≠ l → (Q : ℝ)⁻¹ *
      ∑ j, interaction w (fun k => phase j k * β k) k l = 0 := by
    intro k l hkl
    exact phase_interaction w β phase k l (ho k l hkl)
  refine ⟨hi, ?_⟩
  have hn : ∀ j k, Complex.normSq (phase j k * β k) = Complex.normSq (β k) := by
    intro j k
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, hu, one_pow, one_mul]
  simp only [model_expansion, hn, mul_add, Finset.sum_add_distrib, mul_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hz : (Q : ℝ)⁻¹ * ∑ j, c ^ 2 *
      ∑ k, ∑ l ∈ Finset.univ.erase k, interaction w (fun k => phase j k * β k) k l = 0 := by
    rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l hl
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      hi k l (Ne.symm (Finset.ne_of_mem_erase hl)), mul_zero]
  rw [hz, add_zero]
  have hq : (Q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hQ)
  field_simp

/-- **Wavelet Moran relation and synchrony attribution**, at an arbitrary fixed timescale,
with the interacting-driver decomposition.

This is an exact finite-array specialization: independence is represented by vanishing
complex time cross moments. In particular, `h_noise_spatial` requires distinct locations'
residuals to be orthogonal, and the other orthogonality hypotheses separate the fitted
model, additional influences, and residual noise at every pair of locations. These are
stronger sample conditions than probabilistic independence; independence alone does not
make observed finite-sample cross moments vanish. A response is decomposed into `a` times
the normalized fitted model, an additional influence `extra`, and residual noise `noise`.
With unit response and model power, coherence equals `a`, and response synchrony is
attributable synchrony plus additional synchrony plus `power noise / N`. Thus absence of
additional influences gives the source's approximation with an explicit error at most `1/N`,
and zero residual power gives exact equality. Positive additional synchrony implies strict
excess. The explained fraction is stated for positive response synchrony, with a zero
case separately.

`h_fit` maximizes squared spatial coherence over all positive, unit-power rescalings of
complex driver combinations. Coefficient moduli are effect strengths and arguments are
phase lags, expressed by their polar decomposition. A nonzero complex scalar changes the
normalized model by a unit phase and preserves both its synchrony and coherence magnitude.
The interaction sum uses ordered pairs. Pointwise aligned weighted mean fields reinforce,
while opposing ones cancel, strictly when some overlap is nonzero. For a finite surrogate
ensemble, unit phase factors with zero cross-driver phase moments remove the interactions
in the ensemble average; the common rescaling `c` is held fixed during randomization.

Source: L. W. Sheppard, E. J. Defriez, P. C. Reid and D. C. Reuman, "Synchrony is more than
its top-down and climatic parts: interacting Moran effects on phytoplankton in British
seas", PLoS Computational Biology 15 (2019), e1006744, Methods Eq. 2, Appendix S14 theorem 1,
Appendix S17 theorem 2, and Results Figs. 1 and 3,
https://doi.org/10.1371/journal.pcbi.1006744. -/
public theorem wavelet_moran
    {N T K : ℕ} (hN : 0 < N) (hT : 0 < T) (hK : 0 < K)
    (response : Fin N → Fin T → ℂ) (w : Fin K → Fin N → Fin T → ℂ)
    (β : Fin K → ℂ) (c : ℝ) (hc : 0 < c)
    (h_response_power : power response = 1)
    (h_driver_power : ∀ k, power (w k) = 1)
    (h_model_power : power (driverModel w β c) = 1)
    (h_fit : ∀ (γ : Fin K → ℂ) (d : ℝ), 0 < d → power (driverModel w γ d) = 1 →
      Complex.normSq (spatialCoherence response (driverModel w γ d)) ≤
        Complex.normSq (spatialCoherence response (driverModel w β c)))
    (a : ℂ) (extra noise : Fin N → Fin T → ℂ)
    (h_response : ∀ n t, response n t = a * driverModel w β c n t + extra n t + noise n t)
    (h_model_extra : ∀ n m, timeCross (driverModel w β c n) (extra m) = 0)
    (h_model_noise : ∀ n m, timeCross (driverModel w β c n) (noise m) = 0)
    (h_extra_noise : ∀ n m, timeCross (extra n) (noise m) = 0)
    (h_noise_spatial : ∀ n m, n ≠ m → timeCross (noise n) (noise m) = 0) :
    let model := driverModel w β c
    let coherence := spatialCoherence response model
    let A := attributableSynchrony response model
    (∀ k, β k = (‖β k‖ : ℂ) * Complex.exp ((Complex.arg (β k) : ℂ) * Complex.I))
    ∧ coherence = a
    ∧ 0 ≤ ‖coherence‖ ∧ ‖coherence‖ ≤ 1
    ∧ synchrony response = A + synchrony extra + power noise / (N : ℝ)
    ∧ 0 ≤ power noise / (N : ℝ) ∧ power noise / (N : ℝ) ≤ (N : ℝ)⁻¹
    ∧ (extra = 0 → |synchrony response - A| ≤ (N : ℝ)⁻¹)
    ∧ (extra = 0 → power noise = 0 → synchrony response = A)
    ∧ (0 < synchrony extra → A < synchrony response)
    ∧ (0 < synchrony response →
      0 ≤ explainedFraction response model ∧ explainedFraction response model ≤ 1
      ∧ explainedFraction response model =
        1 - (synchrony extra + power noise / (N : ℝ)) / synchrony response)
    ∧ (synchrony response = 0 → explainedFraction response model = 0)
    ∧ (∀ t, meanField model t = (c : ℂ) * ∑ k, β k * meanField (w k) t)
    ∧ synchrony model = c ^ 2 *
      ((∑ k, Complex.normSq (β k) * synchrony (w k)) +
        ∑ k, ∑ l ∈ Finset.univ.erase k, interaction w β k l)
    ∧ (∀ (z : ℂ), z ≠ 0 →
      let scaledModel := driverModel w (fun k => z * β k) (c / ‖z‖)
      0 < c / ‖z‖ ∧ power scaledModel = 1
      ∧ (∀ n t, scaledModel n t = (z / (‖z‖ : ℂ)) * model n t)
      ∧ synchrony scaledModel = synchrony model
      ∧ Complex.normSq (spatialCoherence response scaledModel) = Complex.normSq coherence)
    ∧ (∀ (k l : Fin K) (q : Fin T → ℝ), k ≠ l →
      (∀ t, β k * meanField (w k) t = (q t : ℂ) * (β l * meanField (w l) t)) →
      ((∀ t, 0 ≤ q t) → 0 ≤ interaction w β k l)
      ∧ ((∀ t, q t ≤ 0) → interaction w β k l ≤ 0)
      ∧ ((∀ t, 0 ≤ q t) → (∃ t, 0 < q t ∧ β l * meanField (w l) t ≠ 0) →
        0 < interaction w β k l)
      ∧ ((∀ t, q t ≤ 0) → (∃ t, q t < 0 ∧ β l * meanField (w l) t ≠ 0) →
        interaction w β k l < 0))
    ∧ (∀ (Q : ℕ), 0 < Q → ∀ (phase : Fin Q → Fin K → ℂ),
      (∀ j k, ‖phase j k‖ = 1) →
      (∀ k l, k ≠ l → (Q : ℂ)⁻¹ * ∑ j, phase j k * star (phase j l) = 0) →
      ((∀ k l, k ≠ l → (Q : ℝ)⁻¹ *
          ∑ j, interaction w (fun k => phase j k * β k) k l = 0)
        ∧ (Q : ℝ)⁻¹ * ∑ j, synchrony (driverModel w (fun k => phase j k * β k) c) =
          c ^ 2 * ∑ k, Complex.normSq (β k) * synchrony (w k)))
    := by
  classical
  have _ := hK
  have _ := h_driver_power
  have _ := h_fit
  dsimp only
  let model := driverModel w β c
  have hm : power model = 1 := h_model_power
  have hd : response = fun n t => a * model n t + extra n t + noise n t := by
    funext n t
    exact h_response n t
  have he : 0 ≤ power extra := power_nonneg extra
  have hn : 0 ≤ power noise := power_nonneg noise
  have hse : 0 ≤ synchrony extra := synchrony_nonneg extra
  have hsm : 0 ≤ synchrony model := synchrony_nonneg model
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp : Complex.normSq a + power extra + power noise = 1 := by
    rw [hd, power_quadratic a model extra noise h_model_extra h_model_noise h_extra_noise,
      hm, mul_one] at h_response_power
    exact h_response_power
  have ha : Complex.normSq a ≤ 1 := by linarith
  have hpn : power noise ≤ 1 := by linarith [Complex.normSq_nonneg a]
  have hco : spatialCoherence response model = a := by
    rw [hd]
    exact coherence_coefficient a model extra noise hm
      (hd ▸ h_response_power) h_model_extra h_model_noise
  have hA : attributableSynchrony response model = Complex.normSq a * synchrony model := by
    simp [attributableSynchrony, hco, mul_comm]
  have hAn : 0 ≤ attributableSynchrony response model := by
    rw [hA]
    exact mul_nonneg (Complex.normSq_nonneg a) hsm
  have hres : 0 ≤ power noise / (N : ℝ) := div_nonneg hn hNr.le
  have hbound : power noise / (N : ℝ) ≤ (N : ℝ)⁻¹ := by
    simpa only [one_div] using div_le_div_of_nonneg_right hpn hNr.le
  have hs : synchrony response =
      attributableSynchrony response model + synchrony extra + power noise / (N : ℝ) := by
    rw [hd, synchrony_quadratic a model extra noise
      h_model_extra h_model_noise h_extra_noise, noise_synchrony noise h_noise_spatial]
    rw [← hA]
    rw [← hd]
  refine ⟨?_, hco, norm_nonneg _, ?_, hs, hres, hbound, ?_, ?_, ?_, ?_, ?_,
    mean_model w β c, model_expansion w β c, ?_, ?_, ?_⟩
  · intro k
    exact (Complex.norm_mul_exp_arg_mul_I (β k)).symm
  · rw [hco]
    rw [← Complex.norm_mul_self_eq_normSq] at ha
    nlinarith [norm_nonneg a]
  · intro hex
    have hz : synchrony extra = 0 := by simp [hex, synchrony, meanField]
    rw [hs, hz, add_zero, add_sub_cancel_left, abs_of_nonneg hres]
    exact hbound
  · intro hex hnoise
    have hz : synchrony extra = 0 := by simp [hex, synchrony, meanField]
    simpa only [hz, hnoise, zero_div, add_zero] using hs
  · intro hex
    linarith
  · intro hsr
    have hle : attributableSynchrony response model ≤ synchrony response := by linarith
    refine ⟨div_nonneg hAn hsr.le, (div_le_one hsr).mpr hle, ?_⟩
    change attributableSynchrony response model / synchrony response = _
    have hsub : attributableSynchrony response model =
        synchrony response - (synchrony extra + power noise / (N : ℝ)) := by linarith
    rw [hsub, sub_div, div_self hsr.ne']
  · intro hsr
    simp [explainedFraction, hsr]
  · intro z hz
    have hu : Complex.normSq (z / (‖z‖ : ℂ)) = 1 := unit_rescale z hz
    have heq : driverModel w (fun k => z * β k) (c / ‖z‖) =
        fun n t => (z / (‖z‖ : ℂ)) * model n t := by
      funext n t
      exact model_rescale w β c z n t
    refine ⟨div_pos hc (norm_pos_iff.mpr hz), ?_,
      model_rescale w β c z, ?_, ?_⟩
    · rw [heq, power_mul, hu, hm, mul_one]
    · rw [heq, synchrony_mul, hu, one_mul]
    · rw [heq, coherence_mul response model _ hu, Complex.normSq_mul,
        Complex.star_def, Complex.normSq_conj, hu, one_mul]
  · intro k l q _
    exact interaction_signs hT w β k l q
  · intro Q hQ phase hu ho
    exact phase_ensemble hQ w β c phase hu ho

end WantedExt.Biology.WaveletMoranWanted
