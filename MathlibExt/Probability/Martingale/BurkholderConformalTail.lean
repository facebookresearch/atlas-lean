/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.BurkholderConformalWalk

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderConformal

/-!
# The tail of the stopped conformal walk, by second moments only

The summed estimate `pathAvg_stopped_le` controls `U_η` along the walk stopped at the exit of
the ball of radius `R`. This file shows that stopping costs little in `L²`, with no maximal
inequality: every step of the walk is a mean-zero move (`sum_stepH`, `sum_stepK`), so squared
norms grow on average by exactly `h²` times the squared amplitude (`avg_norm_sq_step`).

* The stopped walk has second moment at most `|z₀|² + N h² A` (`pathAvg_sqNorm_stopped_le`),
  where `A` bounds `|α|² + |β|² + |γ|² + |κ|²|α|²` on alive histories.
* A dead history ends outside the ball (`not_inBall_of_dead`), so Chebyshev gives
  `R² · P(dead after N steps) ≤ |z₀|² + N h² A` (`sq_mul_pathAvg_dead_le`).
* After death the walk moves and the stopped walk does not; the `L²` distance between them
  grows by `h² A` per step only on dead histories, and death is monotone, so
  `E|walk − stopped walk|² ≤ N h² A · P(dead after N steps)` (`pathAvg_sqDist_le`).

At `N h² = T` (`pathAvg_sqDist_le_time`):
`E|walk − stopped walk|² ≤ T A (|z₀|² + T A) / R²`, uniformly in the step size `h`, so the
stopped walk tends to the walk in `L²` as `R → ∞`, uniformly in `h`.

## Main results

* `pathAvg_add`, `pathAvg_mul_const`, `pathAvg_le_of_step`, `avg_norm_sq_step`.
* `not_inBall_of_dead`, `dead_cons_of_dead`, `pathAvg_dead_mono`.
* `pathAvg_sqNorm_stopped_le`, `sq_mul_pathAvg_dead_le`, `pathAvg_sqDist_le`,
  `pathAvg_sqDist_le_time`.
-/

open Complex ComplexConjugate

/-! ### More on averages over histories -/

lemma pathAvg_add : ∀ (n : ℕ) (f g : List (Fin 4) → ℝ),
    pathAvg n (fun σ => f σ + g σ) = pathAvg n f + pathAvg n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [pathAvg]
      have : (fun σ => (∑ j, (f (j :: σ) + g (j :: σ))) / 4) =
          fun σ => (∑ j, f (j :: σ)) / 4 + (∑ j, g (j :: σ)) / 4 := by
        funext σ
        rw [Finset.sum_add_distrib, add_div]
      rw [this, pathAvg_add n]

lemma pathAvg_mul_const : ∀ (n : ℕ) (f : List (Fin 4) → ℝ) (c : ℝ),
    pathAvg n (fun σ => c * f σ) = c * pathAvg n f
  | 0, _, _ => rfl
  | n + 1, f, c => by
      simp only [pathAvg]
      have : (fun σ => (∑ j, c * f (j :: σ)) / 4) = fun σ => c * ((∑ j, f (j :: σ)) / 4) := by
        funext σ
        rw [← Finset.mul_sum, mul_div_assoc]
      rw [this, pathAvg_mul_const n]

/-- If one step raises `F` on average by at most `c σ`, then after `N` steps the average of `F`
is at most `F []` plus the summed averages of `c`. -/
lemma pathAvg_le_of_step (F c : List (Fin 4) → ℝ)
    (hF : ∀ σ, (∑ j, F (j :: σ)) / 4 ≤ F σ + c σ) :
    ∀ N : ℕ, pathAvg N F ≤ F [] + ∑ n ∈ Finset.range N, pathAvg n c
  | 0 => by simp [pathAvg]
  | N + 1 => by
      calc pathAvg (N + 1) F = pathAvg N fun σ => (∑ j, F (j :: σ)) / 4 := rfl
        _ ≤ pathAvg N fun σ => F σ + c σ := pathAvg_mono N fun σ _ => hF σ
        _ = pathAvg N F + pathAvg N c := pathAvg_add N F c
        _ ≤ F [] + ∑ n ∈ Finset.range (N + 1), pathAvg n c := by
          rw [Finset.sum_range_succ]
          linarith [pathAvg_le_of_step F c hF N]

/-- A mean-zero move raises the squared norm on average by exactly the mean squared move. -/
lemma avg_norm_sq_step (z : ℂ) (v : Fin 4 → ℂ) (hv : ∑ j, v j = 0) (h : ℝ) :
    (∑ j, ‖z + h * v j‖ ^ 2) / 4 = ‖z‖ ^ 2 + h ^ 2 * ((∑ j, ‖v j‖ ^ 2) / 4) := by
  have key : ∀ j, ‖z + h * v j‖ ^ 2 =
      ‖z‖ ^ 2 + h ^ 2 * ‖v j‖ ^ 2 + 2 * (z * conj ((h : ℂ) * v j)).re := by
    intro j
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add,
      Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  have hre : ∑ j, (z * conj ((h : ℂ) * v j)).re = 0 := by
    rw [← Complex.re_sum, ← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, hv]
    simp
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, hre, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### Squared norms and the amplitude of a step -/

/-- The squared norm of a position `(X, Y)`. -/
noncomputable def sqNorm (z : ℂ × ℂ) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

namespace ConfScheme

variable (S : ConfScheme) (h : ℝ)

/-- The mean squared move of a step after history `σ`, per unit step size:
`|α|² + |β|² + |γ|² + |κ|²|α|²`. -/
noncomputable def ampSq (σ : List (Fin 4)) : ℝ :=
  ‖S.α σ‖ ^ 2 + ‖S.β σ‖ ^ 2 + ‖S.γ σ‖ ^ 2 + ‖S.κ σ‖ ^ 2 * ‖S.α σ‖ ^ 2

/-- One step raises the squared norm on average by exactly `h²` times the squared amplitude. -/
lemma avg_sqNorm_step (σ : List (Fin 4)) (z : ℂ × ℂ) :
    (∑ j, sqNorm (S.step h σ z j)) / 4 = sqNorm z + h ^ 2 * S.ampSq σ := by
  have h1 := avg_norm_sq_step z.1 _ (sum_stepH (S.α σ) (S.β σ) (S.γ σ)) h
  have h2 := avg_norm_sq_step z.2 _ (sum_stepK (S.κ σ) (S.α σ)) h
  have n1 := sum_norm_stepH_sq (S.α σ) (S.β σ) (S.γ σ)
  have n2 := sum_norm_stepK_sq (S.κ σ) (S.α σ)
  simp only [one_mul] at n1 n2
  simp only [sqNorm, step, Finset.sum_add_distrib, add_div, ampSq]
  rw [h1, h2, n1, n2]
  ring

/-- Indicator of a dead history: the walk has left the ball of radius `R`. -/
noncomputable def dead (R : ℝ) (z₀ : ℂ × ℂ) (σ : List (Fin 4)) : ℝ :=
  if (S.stopped h R z₀ σ).2 then 0 else 1

variable {S h} {R : ℝ} {z₀ : ℂ × ℂ}

/-- A dead history ends outside the ball. -/
lemma not_inBall_of_dead : ∀ σ : List (Fin 4), (S.stopped h R z₀ σ).2 = false →
    ¬ InBall R (S.stopped h R z₀ σ).1
  | [], hb => by simpa [stopped] using hb
  | j :: σ, hb => by
      by_cases hσ : (S.stopped h R z₀ σ).2 = true
      · simp only [stopped, hσ, ↓reduceIte] at hb ⊢
        simpa using hb
      · have hσ' : (S.stopped h R z₀ σ).2 = false := by simpa using hσ
        simp only [stopped, hσ'] at hb ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
        exact not_inBall_of_dead σ hb

/-- A dead walk is frozen. -/
lemma stopped_cons_of_dead (j : Fin 4) (σ : List (Fin 4))
    (hσ : (S.stopped h R z₀ σ).2 = false) : S.stopped h R z₀ (j :: σ) = S.stopped h R z₀ σ := by
  simp [stopped, hσ]

/-- A history that is dead stays dead. -/
lemma dead_cons_of_dead (j : Fin 4) (σ : List (Fin 4)) :
    S.dead h R z₀ σ ≤ S.dead h R z₀ (j :: σ) := by
  by_cases hσ : (S.stopped h R z₀ σ).2 = true
  · simp only [dead, hσ, ↓reduceIte]
    split_ifs <;> norm_num
  · have hσ' : (S.stopped h R z₀ σ).2 = false := by simpa using hσ
    simp only [dead, stopped_cons_of_dead j σ hσ', le_refl]

lemma dead_nonneg (σ : List (Fin 4)) : 0 ≤ S.dead h R z₀ σ := by
  unfold dead
  split_ifs <;> norm_num

/-- The probability of being dead is nondecreasing in time. -/
lemma pathAvg_dead_mono {n N : ℕ} (hnN : n ≤ N) :
    pathAvg n (S.dead h R z₀) ≤ pathAvg N (S.dead h R z₀) := by
  refine monotone_nat_of_le_succ (f := fun n => pathAvg n (S.dead h R z₀)) (fun n => ?_) hnN
  calc pathAvg n (S.dead h R z₀) = pathAvg n fun σ => (∑ _j : Fin 4, S.dead h R z₀ σ) / 4 := by
        congr 1
        funext σ
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ pathAvg n fun σ => (∑ j, S.dead h R z₀ (j :: σ)) / 4 :=
        pathAvg_mono n fun σ _ => by
          gcongr with j _
          exact dead_cons_of_dead j σ
    _ = pathAvg (n + 1) (S.dead h R z₀) := rfl

/-- Off the ball of radius `R ≥ 0`, the squared norm exceeds `R²`. -/
lemma sq_le_sqNorm_of_not_inBall (hR : 0 ≤ R) {z : ℂ × ℂ} (hz : ¬ InBall R z) :
    R ^ 2 ≤ sqNorm z := by
  unfold sqNorm
  rcases not_and_or.mp hz with h1 | h1 <;> push Not at h1 <;> nlinarith [sq_nonneg ‖z.1‖,
    sq_nonneg ‖z.2‖, norm_nonneg z.1, norm_nonneg z.2]

lemma sq_mul_dead_le (hR : 0 ≤ R) (σ : List (Fin 4)) :
    R ^ 2 * S.dead h R z₀ σ ≤ sqNorm (S.stopped h R z₀ σ).1 := by
  unfold dead
  by_cases hσ : (S.stopped h R z₀ σ).2 = true
  · simp only [hσ, ↓reduceIte, mul_zero]
    unfold sqNorm
    positivity
  · have hσ' : (S.stopped h R z₀ σ).2 = false := by simpa using hσ
    simp only [hσ', Bool.false_eq_true, ↓reduceIte, mul_one]
    exact sq_le_sqNorm_of_not_inBall hR (not_inBall_of_dead σ hσ')

end ConfScheme

open ConfScheme

/-! ### Second moment of the stopped walk, and the exit probability -/

/-- **Second moment of the stopped walk.** If the squared amplitude is at most `A` on alive
histories, the stopped walk has `E|Z_N|² ≤ |z₀|² + N h² A`. -/
theorem pathAvg_sqNorm_stopped_le (S : ConfScheme) (h R : ℝ) (z₀ : ℂ × ℂ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ σ, (S.stopped h R z₀ σ).2 = true → S.ampSq σ ≤ A) (N : ℕ) :
    pathAvg N (fun σ => sqNorm (S.stopped h R z₀ σ).1) ≤ sqNorm z₀ + N * (h ^ 2 * A) := by
  have := pathAvg_le_of_step (fun σ => sqNorm (S.stopped h R z₀ σ).1) (fun _ => h ^ 2 * A)
    (fun σ => by
      by_cases hσ : (S.stopped h R z₀ σ).2 = true
      · simp only [stopped, hσ, ↓reduceIte]
        rw [avg_sqNorm_step]
        have := hA σ hσ
        gcongr
      · have hσ' : (S.stopped h R z₀ σ).2 = false := by simpa using hσ
        simp only [stopped_cons_of_dead _ σ hσ', Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have : 0 ≤ h ^ 2 * A := by positivity
        push_cast
        linarith) N
  simpa [pathAvg_const, stopped] using this

/-- **Exit probability (Chebyshev, no maximal inequality).** `R² · P(dead after N steps)` is at
most `|z₀|² + N h² A`. -/
theorem sq_mul_pathAvg_dead_le (S : ConfScheme) (h : ℝ) {R : ℝ} (hR : 0 ≤ R) (z₀ : ℂ × ℂ)
    {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ σ, (S.stopped h R z₀ σ).2 = true → S.ampSq σ ≤ A) (N : ℕ) :
    R ^ 2 * pathAvg N (S.dead h R z₀) ≤ sqNorm z₀ + N * (h ^ 2 * A) := by
  rw [← pathAvg_mul_const]
  exact (pathAvg_mono N fun σ _ => sq_mul_dead_le hR σ).trans
    (pathAvg_sqNorm_stopped_le S h R z₀ hA0 hA N)

/-! ### The walk against the stopped walk -/

/-- The squared distance between the walk and the stopped walk after history `σ`. -/
noncomputable def ConfScheme.sqDist (S : ConfScheme) (h R : ℝ) (z₀ : ℂ × ℂ)
    (σ : List (Fin 4)) : ℝ :=
  ‖(S.pos h z₀ σ).1 - (S.stopped h R z₀ σ).1.1‖ ^ 2 +
    ‖(S.pos h z₀ σ).2 - (S.stopped h R z₀ σ).1.2‖ ^ 2

/-- One step raises the squared distance on average by `h²` times the squared amplitude, and
only on dead histories. -/
lemma ConfScheme.avg_sqDist_step (S : ConfScheme) (h R : ℝ) (z₀ : ℂ × ℂ) (σ : List (Fin 4)) :
    (∑ j, S.sqDist h R z₀ (j :: σ)) / 4 =
      S.sqDist h R z₀ σ + h ^ 2 * (S.ampSq σ * S.dead h R z₀ σ) := by
  by_cases hσ : (S.stopped h R z₀ σ).2 = true
  · have h0 : S.sqDist h R z₀ σ = 0 := by
      simp [ConfScheme.sqDist, stopped_fst_of_alive σ hσ]
    have hj : ∀ j, S.sqDist h R z₀ (j :: σ) = 0 := fun j => by
      simp only [ConfScheme.sqDist, pos, stopped, hσ, ↓reduceIte, stopped_fst_of_alive σ hσ]
      simp
    simp [hj, h0, ConfScheme.dead, hσ]
  · have hσ' : (S.stopped h R z₀ σ).2 = false := by simpa using hσ
    have e1 : ∀ j, (S.pos h z₀ (j :: σ)).1 - (S.stopped h R z₀ (j :: σ)).1.1 =
        ((S.pos h z₀ σ).1 - (S.stopped h R z₀ σ).1.1) +
          h * stepH (S.α σ) (S.β σ) (S.γ σ) j := fun j => by
      rw [stopped_cons_of_dead j σ hσ']
      simp only [pos, step]
      ring
    have e2 : ∀ j, (S.pos h z₀ (j :: σ)).2 - (S.stopped h R z₀ (j :: σ)).1.2 =
        ((S.pos h z₀ σ).2 - (S.stopped h R z₀ σ).1.2) + h * stepK (S.κ σ) (S.α σ) j :=
      fun j => by
        rw [stopped_cons_of_dead j σ hσ']
        simp only [pos, step]
        ring
    have h1 := avg_norm_sq_step ((S.pos h z₀ σ).1 - (S.stopped h R z₀ σ).1.1) _
      (sum_stepH (S.α σ) (S.β σ) (S.γ σ)) h
    have h2 := avg_norm_sq_step ((S.pos h z₀ σ).2 - (S.stopped h R z₀ σ).1.2) _
      (sum_stepK (S.κ σ) (S.α σ)) h
    have n1 := sum_norm_stepH_sq (S.α σ) (S.β σ) (S.γ σ)
    have n2 := sum_norm_stepK_sq (S.κ σ) (S.α σ)
    simp only [one_mul] at n1 n2
    simp only [ConfScheme.sqDist, e1, e2, Finset.sum_add_distrib, add_div]
    rw [h1, h2, n1, n2]
    simp only [ConfScheme.dead, hσ', Bool.false_eq_true, ↓reduceIte, ConfScheme.ampSq]
    ring

/-- **The walk against the stopped walk in `L²`.** If the squared amplitude is at most `A` on
every history, `E|walk − stopped walk|² ≤ N h² A · P(dead after N steps)`. -/
theorem pathAvg_sqDist_le (S : ConfScheme) (h R : ℝ) (z₀ : ℂ × ℂ) {A : ℝ}
    (hA : ∀ σ, S.ampSq σ ≤ A) (N : ℕ) :
    pathAvg N (S.sqDist h R z₀) ≤ N * (h ^ 2 * A) * pathAvg N (S.dead h R z₀) := by
  have step := pathAvg_le_of_step (S.sqDist h R z₀) (fun σ => h ^ 2 * A * S.dead h R z₀ σ)
    (fun σ => by
      rw [ConfScheme.avg_sqDist_step]
      have := mul_le_mul_of_nonneg_right (hA σ)
        (dead_nonneg (S := S) (h := h) (R := R) (z₀ := z₀) σ)
      have h2 : 0 ≤ h ^ 2 := sq_nonneg h
      nlinarith) N
  have h0 : S.sqDist h R z₀ [] = 0 := by simp [ConfScheme.sqDist, pos, stopped]
  have hA0 : 0 ≤ h ^ 2 * A := mul_nonneg (sq_nonneg h)
    ((add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hA []))
  have hsum : ∑ n ∈ Finset.range N, pathAvg n (fun σ => h ^ 2 * A * S.dead h R z₀ σ) ≤
      ∑ _n ∈ Finset.range N, h ^ 2 * A * pathAvg N (S.dead h R z₀) := by
    gcongr with n hn
    rw [pathAvg_mul_const]
    exact mul_le_mul_of_nonneg_left
      (pathAvg_dead_mono (Finset.mem_range.mp hn).le) hA0
  rw [h0, zero_add] at step
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  linarith

/-- **The stopped walk tends to the walk in `L²`, uniformly in the step size.** At time
`T = N h²`, with squared amplitudes at most `A` and a ball of radius `R > 0`,
`E|walk − stopped walk|² ≤ T A (|z₀|² + T A) / R²`. -/
theorem pathAvg_sqDist_le_time (S : ConfScheme) (h : ℝ) {R : ℝ} (hR : 0 < R) (z₀ : ℂ × ℂ)
    {A : ℝ} (hA : ∀ σ, S.ampSq σ ≤ A) (N : ℕ) (T : ℝ) (hT : N * h ^ 2 = T) :
    pathAvg N (S.sqDist h R z₀) ≤ T * A * (sqNorm z₀ + T * A) / R ^ 2 := by
  have hA0 : 0 ≤ A :=
    (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hA [])
  have hT0 : 0 ≤ T := hT ▸ mul_nonneg (Nat.cast_nonneg N) (sq_nonneg h)
  have hd := sq_mul_pathAvg_dead_le S h hR.le z₀ hA0 (fun σ _ => hA σ) N
  have hs := pathAvg_sqDist_le S h R z₀ hA N
  have e : (N : ℝ) * (h ^ 2 * A) = T * A := by rw [← hT]; ring
  rw [e] at hd hs
  rw [le_div_iff₀ (by positivity)]
  have hTA : 0 ≤ T * A := mul_nonneg hT0 hA0
  nlinarith [mul_le_mul_of_nonneg_left hd hTA]

end MathlibExt.Probability.Martingale.BurkholderConformal
