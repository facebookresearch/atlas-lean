/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.BurkholderConformalLimit
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderConformal

/-!
# Pairing the conformal walk with a bounded test function

`pathAvg_rpow_stopped_le` bounds the `p`-th moment of the transform `Y` of the conformal walk
*stopped at the exit of a ball*. The Beurling representation pairs the *unstopped* `Y_N` with a
bounded test function `G`. This file closes that gap and pairs.

* Averages over histories are normalised finite sums over `histories n`
  (`pathAvg_eq_sum`), so Hölder's inequality for finite sums transfers
  (`pathAvg_mul_le_holder`). Cauchy–Schwarz is proved directly from the discriminant
  (`pathAvg_mul_sq_le`), and `|E F| ≤ M (E D)^{1/2}` whenever `|F| ≤ M √D`
  (`abs_pathAvg_le_mul_sqrt`).
* `Y` side: `|E Re(Y_N Ḡ) - E Re(Y_stop Ḡ)| ≤ K (T A (|z₀|² + T A) / R²)^{1/2}` for `|G| ≤ K`
  (`abs_pathAvg_pairing_sub_le`), from the `L²` tail bound `pathAvg_sqDist_le_time`.
* `X` side: if the unstopped `X` stays in the ball of radius `M`, so does the stopped `X`
  (`norm_stopped_fst_le`), and `|a^p - b^p| ≤ p M^{p-1} |a - b|` on `[0, M]`
  (`abs_rpow_sub_rpow_le`, Bernoulli), so `E|X_stop|^p ≤ E|X_N|^p + p M^{p-1}(…)^{1/2}`
  (`pathAvg_rpow_stopped_fst_le`).
* **`abs_pathAvg_pairing_le`**: for `p ≥ 2` with Hölder conjugate `q`, every `ε > 0` has a
  `δ > 0` such that every scheme from `(x₀, 0)` with bounded amplitudes, bounded `X`, squared
  amplitude at most `A` and the sharp range `p|κ|² ≤ 2(p-1)`, run with `|h| ≤ δ` up to time
  `N h² = T`, and every `G` with `|G| ≤ K`, satisfy
  `|E Re(Y_N Ḡ)| ≤ ((p-1)^p E|X_N|^p + ε)^{1/p} (E|G|^q)^{1/q} + ε`.
  No stopping and no ball remain in the statement.

## Main results

* `histories`, `mem_histories`, `pathAvg_eq_sum`.
* `pathAvg_nonneg`, `pathAvg_sub`, `abs_pathAvg_le`, `pathAvg_mul_sq_le`,
  `pathAvg_mul_le_holder`, `abs_pathAvg_le_mul_sqrt`.
* `abs_pathAvg_pairing_sub_le`.
* `abs_rpow_sub_rpow_le`, `norm_stopped_fst_le`, `pathAvg_rpow_stopped_fst_le`.
* `abs_pathAvg_re_mul_conj_le`, `abs_pathAvg_pairing_le`.
-/

open Complex ComplexConjugate ConfScheme

/-! ### Averages are normalised finite sums -/

/-- The histories of length `n` (newest step first). -/
noncomputable def histories : ℕ → Finset (List (Fin 4))
  | 0 => {[]}
  | n + 1 => (Finset.univ ×ˢ histories n).image fun q => q.1 :: q.2

lemma mem_histories : ∀ (n : ℕ) (σ : List (Fin 4)), σ ∈ histories n ↔ σ.length = n
  | 0, σ => by cases σ <;> simp [histories]
  | n + 1, [] => by simp [histories]
  | n + 1, j :: σ => by
      simp only [histories, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
        Prod.exists, List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨a, b, hb, rfl, rfl⟩
        exact (mem_histories n b).mp hb
      · intro h
        exact ⟨j, σ, (mem_histories n σ).mpr h, rfl, rfl⟩

lemma pathAvg_eq_sum : ∀ (n : ℕ) (f : List (Fin 4) → ℝ),
    pathAvg n f = (∑ σ ∈ histories n, f σ) / 4 ^ n
  | 0, f => by simp [pathAvg, histories]
  | n + 1, f => by
      have hinj : Set.InjOn (fun q : Fin 4 × List (Fin 4) => q.1 :: q.2)
          ((Finset.univ ×ˢ histories n : Finset (Fin 4 × List (Fin 4))) : Set _) :=
          fun a _ b _ hab => by
        simp only [List.cons.injEq] at hab
        exact Prod.ext hab.1 hab.2
      rw [show pathAvg (n + 1) f = pathAvg n fun σ => (∑ j, f (j :: σ)) / 4 from rfl,
        pathAvg_eq_sum n, histories, Finset.sum_image hinj, Finset.sum_product,
        Finset.sum_comm, ← Finset.sum_div, div_div, pow_succ, mul_comm (4 : ℝ)]

lemma pathAvg_nonneg (n : ℕ) {f : List (Fin 4) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    0 ≤ pathAvg n f := by
  have := pathAvg_mono n (f := fun _ => 0) (g := f) fun σ _ => hf σ
  rwa [pathAvg_const] at this

lemma pathAvg_sub (n : ℕ) (f g : List (Fin 4) → ℝ) :
    pathAvg n (fun σ => f σ - g σ) = pathAvg n f - pathAvg n g := by
  have e : (fun σ => f σ - g σ) = fun σ => f σ + (-1) * g σ := by
    funext σ; ring
  rw [e, pathAvg_add n f (fun σ => (-1) * g σ), pathAvg_mul_const]
  ring

lemma abs_pathAvg_le (n : ℕ) (f : List (Fin 4) → ℝ) :
    |pathAvg n f| ≤ pathAvg n fun σ => |f σ| := by
  rw [abs_le]
  constructor
  · have h := pathAvg_mono n (f := fun σ => (-1) * |f σ|) (g := f)
      fun σ _ => by linarith [neg_abs_le (f σ)]
    rw [pathAvg_mul_const] at h
    linarith
  · exact pathAvg_mono n fun σ _ => le_abs_self _

/-- **Cauchy–Schwarz for averages over histories.** -/
theorem pathAvg_mul_sq_le (n : ℕ) (f g : List (Fin 4) → ℝ) :
    pathAvg n (fun σ => f σ * g σ) ^ 2 ≤
      pathAvg n (fun σ => f σ ^ 2) * pathAvg n (fun σ => g σ ^ 2) := by
  have hx : ∀ x : ℝ, 0 ≤ pathAvg n (fun σ => g σ ^ 2) * (x * x) +
      2 * pathAvg n (fun σ => f σ * g σ) * x + pathAvg n (fun σ => f σ ^ 2) := by
    intro x
    have h0 : 0 ≤ pathAvg n (fun σ => (f σ + x * g σ) ^ 2) :=
      pathAvg_nonneg n fun σ => sq_nonneg _
    have e : (fun σ => (f σ + x * g σ) ^ 2) =
        fun σ => (x * x) * g σ ^ 2 + ((2 * x) * (f σ * g σ) + f σ ^ 2) := by
      funext σ; ring
    rw [e, pathAvg_add n (fun σ => (x * x) * g σ ^ 2)
        (fun σ => (2 * x) * (f σ * g σ) + f σ ^ 2),
      pathAvg_add n (fun σ => (2 * x) * (f σ * g σ)) (fun σ => f σ ^ 2),
      pathAvg_mul_const, pathAvg_mul_const] at h0
    linarith
  have hd := discrim_le_zero hx
  unfold discrim at hd
  nlinarith

/-- **Hölder's inequality for averages over histories**, nonnegative functions. -/
theorem pathAvg_mul_le_holder {p q : ℝ} (hpq : p.HolderConjugate q) (n : ℕ)
    {f g : List (Fin 4) → ℝ} (hf : ∀ σ, 0 ≤ f σ) (hg : ∀ σ, 0 ≤ g σ) :
    pathAvg n (fun σ => f σ * g σ) ≤
      pathAvg n (fun σ => f σ ^ p) ^ (1 / p) * pathAvg n (fun σ => g σ ^ q) ^ (1 / q) := by
  have hc : (0 : ℝ) < 4 ^ n := by positivity
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg (histories n) hpq (fun σ _ => hf σ)
    (fun σ _ => hg σ)
  rw [pathAvg_eq_sum, pathAvg_eq_sum, pathAvg_eq_sum]
  have hA : 0 ≤ ∑ σ ∈ histories n, f σ ^ p :=
    Finset.sum_nonneg fun σ _ => Real.rpow_nonneg (hf σ) _
  have hB : 0 ≤ ∑ σ ∈ histories n, g σ ^ q :=
    Finset.sum_nonneg fun σ _ => Real.rpow_nonneg (hg σ) _
  rw [Real.div_rpow hA hc.le, Real.div_rpow hB hc.le, div_mul_div_comm,
    ← Real.rpow_add hc, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  rw [one_div, one_div] at H
  exact div_le_div_of_nonneg_right H hc.le

/-- If `|F| ≤ M √D` pointwise then `|E F| ≤ M (E D)^{1/2}`. -/
theorem abs_pathAvg_le_mul_sqrt (n : ℕ) {F D : List (Fin 4) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hD : ∀ σ, 0 ≤ D σ) (hF : ∀ σ, |F σ| ≤ M * √(D σ)) :
    |pathAvg n F| ≤ M * √(pathAvg n D) := by
  have h1 := (abs_pathAvg_le n F).trans (pathAvg_mono n (g := fun σ => M * √(D σ))
    fun σ _ => hF σ)
  rw [pathAvg_mul_const] at h1
  have cs := pathAvg_mul_sq_le n (fun σ => √(D σ)) (fun _ => 1)
  have e : (fun σ => √(D σ) ^ 2) = D := funext fun σ => Real.sq_sqrt (hD σ)
  simp only [mul_one, one_pow, pathAvg_const] at cs
  rw [e] at cs
  have h2 : pathAvg n (fun σ => √(D σ)) ≤ √(pathAvg n D) :=
    (le_abs_self _).trans (Real.abs_le_sqrt cs)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hM)

/-! ### The `Y` side: pairing the walk and the stopped walk -/

lemma norm_snd_sub_le_sqrt_sqDist (S : ConfScheme) (h R : ℝ) (z₀ : ℂ × ℂ) (σ : List (Fin 4)) :
    ‖(S.pos h z₀ σ).2 - (S.stopped h R z₀ σ).1.2‖ ≤ √(S.sqDist h R z₀ σ) := by
  have := Real.abs_le_sqrt (x := ‖(S.pos h z₀ σ).2 - (S.stopped h R z₀ σ).1.2‖)
    (y := S.sqDist h R z₀ σ) (by
      unfold ConfScheme.sqDist; exact le_add_of_nonneg_left (sq_nonneg _))
  rwa [abs_of_nonneg (norm_nonneg _)] at this

lemma norm_fst_sub_le_sqrt_sqDist (S : ConfScheme) (h R : ℝ) (z₀ : ℂ × ℂ) (σ : List (Fin 4)) :
    ‖(S.pos h z₀ σ).1 - (S.stopped h R z₀ σ).1.1‖ ≤ √(S.sqDist h R z₀ σ) := by
  have := Real.abs_le_sqrt (x := ‖(S.pos h z₀ σ).1 - (S.stopped h R z₀ σ).1.1‖)
    (y := S.sqDist h R z₀ σ) (by
      unfold ConfScheme.sqDist; exact le_add_of_nonneg_right (sq_nonneg _))
  rwa [abs_of_nonneg (norm_nonneg _)] at this

lemma sqDist_nonneg (S : ConfScheme) (h R : ℝ) (z₀ : ℂ × ℂ) (σ : List (Fin 4)) :
    0 ≤ S.sqDist h R z₀ σ := by
  unfold ConfScheme.sqDist; positivity

/-- **Pairing the walk and the stopped walk.** For a test function `|G| ≤ K` and squared
amplitudes at most `A`, at time `T = N h²` and ball radius `R > 0`,
`|E Re(Y_N Ḡ) - E Re(Y_stop Ḡ)| ≤ K (T A (|z₀|² + T A) / R²)^{1/2}`, uniformly in `h`. -/
theorem abs_pathAvg_pairing_sub_le (S : ConfScheme) (h : ℝ) {R : ℝ} (hR : 0 < R) (z₀ : ℂ × ℂ)
    {A : ℝ} (hA : ∀ σ, S.ampSq σ ≤ A) (G : List (Fin 4) → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hG : ∀ σ, ‖G σ‖ ≤ K) (N : ℕ) (T : ℝ) (hT : N * h ^ 2 = T) :
    |pathAvg N (fun σ => ((S.pos h z₀ σ).2 * conj (G σ)).re) -
        pathAvg N (fun σ => ((S.stopped h R z₀ σ).1.2 * conj (G σ)).re)| ≤
      K * √(T * A * (sqNorm z₀ + T * A) / R ^ 2) := by
  rw [← pathAvg_sub]
  refine (abs_pathAvg_le_mul_sqrt N hK (sqDist_nonneg S h R z₀) fun σ => ?_).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (pathAvg_sqDist_le_time S h hR z₀ hA N T hT)) hK)
  rw [← Complex.sub_re, ← sub_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, mul_comm]
  exact mul_le_mul (hG σ) (norm_snd_sub_le_sqrt_sqDist S h R z₀ σ) (norm_nonneg _) hK

/-! ### The `X` side: a bounded `X` loses nothing at the exit -/

/-- Bernoulli in Lipschitz form: `a^p - b^p ≤ p M^{p-1} |a - b|` for `0 ≤ a ≤ M`, `0 ≤ b`. -/
lemma rpow_sub_rpow_le {p a b M : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M) :
    a ^ p - b ^ p ≤ p * M ^ (p - 1) * |a - b| := by
  have hM1 : 0 ≤ M ^ (p - 1) := Real.rpow_nonneg (ha.trans haM) _
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [Real.zero_rpow (by linarith)]
    have := Real.rpow_nonneg hb p
    have : 0 ≤ p * M ^ (p - 1) * |0 - b| := by positivity
    linarith
  have hs : -1 ≤ b / a - 1 := by have := div_nonneg hb ha; linarith
  have hB := one_add_mul_self_le_rpow_one_add hs hp
  rw [add_sub_cancel, Real.div_rpow hb ha] at hB
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha' p
  have e : a ^ p * (b / a - 1) = (b - a) * a ^ (p - 1) := by
    rw [Real.rpow_sub_one ha'.ne']
    field_simp
  have key : a ^ p + p * ((b - a) * a ^ (p - 1)) ≤ b ^ p := by
    rw [← e]
    have := mul_le_mul_of_nonneg_left hB hap.le
    rw [mul_div_cancel₀ _ hap.ne'] at this
    nlinarith
  have hpow : a ^ (p - 1) ≤ M ^ (p - 1) := Real.rpow_le_rpow ha haM (by linarith)
  have hp0 : 0 ≤ p := by linarith
  have h1 : p * ((a - b) * a ^ (p - 1)) ≤ p * (|a - b| * M ^ (p - 1)) := by
    apply mul_le_mul_of_nonneg_left _ hp0
    exact mul_le_mul (le_abs_self _) hpow (Real.rpow_nonneg ha _) (abs_nonneg _)
  nlinarith

/-- `|a^p - b^p| ≤ p M^{p-1} |a - b|` on `[0, M]`. -/
lemma abs_rpow_sub_rpow_le {p a b M : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M)
    (hbM : b ≤ M) : |a ^ p - b ^ p| ≤ p * M ^ (p - 1) * |a - b| := by
  rw [abs_le]
  have h1 := rpow_sub_rpow_le hp ha hb haM
  have h2 := rpow_sub_rpow_le hp hb ha hbM
  rw [abs_sub_comm] at h2
  constructor <;> linarith

/-- If the walk's `X` stays in the ball of radius `M`, so does the stopped walk's. -/
lemma norm_stopped_fst_le {S : ConfScheme} {h R M : ℝ} {z₀ : ℂ × ℂ}
    (hM : ∀ σ, ‖(S.pos h z₀ σ).1‖ ≤ M) : ∀ σ, ‖(S.stopped h R z₀ σ).1.1‖ ≤ M
  | [] => by simpa [stopped, pos] using hM []
  | j :: σ => by
      by_cases hσ : (S.stopped h R z₀ σ).2 = true
      · simp only [stopped, hσ, ↓reduceIte]
        rw [stopped_fst_of_alive σ hσ]
        exact hM (j :: σ)
      · have hσ' : (S.stopped h R z₀ σ).2 = false := by simpa using hσ
        rw [stopped_cons_of_dead j σ hσ']
        exact norm_stopped_fst_le hM σ

/-- **The `X` side.** If the walk's `X` stays in the ball of radius `M`, then at time
`T = N h²`, `E|X_stop|^p ≤ E|X_N|^p + p M^{p-1} (T A (|z₀|² + T A) / R²)^{1/2}`. -/
theorem pathAvg_rpow_stopped_fst_le (S : ConfScheme) (h : ℝ) {R : ℝ} (hR : 0 < R) (z₀ : ℂ × ℂ)
    {A : ℝ} (hA : ∀ σ, S.ampSq σ ≤ A) {p M : ℝ} (hp : 1 ≤ p)
    (hM : ∀ σ, ‖(S.pos h z₀ σ).1‖ ≤ M) (N : ℕ) (T : ℝ) (hT : N * h ^ 2 = T) :
    pathAvg N (fun σ => ‖(S.stopped h R z₀ σ).1.1‖ ^ p) ≤
      pathAvg N (fun σ => ‖(S.pos h z₀ σ).1‖ ^ p) +
        p * M ^ (p - 1) * √(T * A * (sqNorm z₀ + T * A) / R ^ 2) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM [])
  have hc : 0 ≤ p * M ^ (p - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg hM0 _)
  have key := abs_pathAvg_le_mul_sqrt N hc (sqDist_nonneg S h R z₀)
    (F := fun σ => ‖(S.stopped h R z₀ σ).1.1‖ ^ p - ‖(S.pos h z₀ σ).1‖ ^ p) fun σ => by
      refine (abs_rpow_sub_rpow_le hp (norm_nonneg _) (norm_nonneg _)
        (norm_stopped_fst_le hM σ) (hM σ)).trans (mul_le_mul_of_nonneg_left ?_ hc)
      rw [abs_sub_comm]
      exact (abs_norm_sub_norm_le _ _).trans (norm_fst_sub_le_sqrt_sqDist S h R z₀ σ)
  rw [pathAvg_sub] at key
  have := (le_abs_self _).trans (key.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (pathAvg_sqDist_le_time S h hR z₀ hA N T hT)) hc))
  linarith

/-! ### Pairing the unstopped walk -/

/-- Hölder for a complex pairing: `|E Re(Y Ḡ)| ≤ (E|Y|^p)^{1/p} (E|G|^q)^{1/q}`. -/
theorem abs_pathAvg_re_mul_conj_le {p q : ℝ} (hpq : p.HolderConjugate q) (n : ℕ)
    (Y G : List (Fin 4) → ℂ) :
    |pathAvg n (fun σ => (Y σ * conj (G σ)).re)| ≤
      pathAvg n (fun σ => ‖Y σ‖ ^ p) ^ (1 / p) * pathAvg n (fun σ => ‖G σ‖ ^ q) ^ (1 / q) := by
  refine (abs_pathAvg_le n _).trans ((pathAvg_mono n (g := fun σ => ‖Y σ‖ * ‖G σ‖)
    fun σ _ => ?_).trans (pathAvg_mul_le_holder hpq n (fun σ => norm_nonneg _)
      fun σ => norm_nonneg _))
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_conj]

lemma mul_le_of_le_div_add_one {K ε e : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (he : e ≤ ε / (K + 1)) :
    K * e ≤ ε := by
  have h1 : K * e ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left he hK
  have h2 : K * (ε / (K + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Pairing the conformal walk with a bounded test function, no stopping.** For `p ≥ 2` with
Hölder conjugate `q`, bounds `L` (amplitudes), `M` (the walk's `X`), `A` (squared amplitude), `K`
(the test function), a time `T ≥ 0` and `ε > 0`, there is `δ > 0` such that every scheme from
`(x₀, 0)` in the sharp range `p|κ|² ≤ 2(p-1)`, run with `|h| ≤ δ` for `N = T/h²` steps, and
every `G` with `|G| ≤ K` satisfy
`|E Re(Y_N Ḡ)| ≤ ((p-1)^p E|X_N|^p + ε)^{1/p} (E|G|^q)^{1/q} + ε`. -/
theorem abs_pathAvg_pairing_le {p q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q)
    {L M A K T : ℝ} (hM0 : 0 ≤ M) (hA0 : 0 ≤ A) (hK : 0 ≤ K) (hT0 : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : ConfScheme) (x₀ : ℂ) (h : ℝ), |h| ≤ δ → ‖x₀‖ ≤ M →
      (∀ σ, ‖S.α σ‖ + ‖S.β σ‖ + ‖S.γ σ‖ ≤ L ∧ ‖S.κ σ‖ * ‖S.α σ‖ ≤ L ∧
        p * ‖S.κ σ‖ ^ 2 ≤ 2 * (p - 1)) →
      (∀ σ, S.ampSq σ ≤ A) → (∀ σ, ‖(S.pos h (x₀, 0) σ).1‖ ≤ M) →
      ∀ G : List (Fin 4) → ℂ, (∀ σ, ‖G σ‖ ≤ K) → ∀ N : ℕ, N * h ^ 2 = T →
        |pathAvg N (fun σ => ((S.pos h (x₀, 0) σ).2 * conj (G σ)).re)| ≤
          ((p - 1) ^ p * pathAvg N (fun σ => ‖(S.pos h (x₀, 0) σ).1‖ ^ p) + ε) ^ (1 / p) *
            pathAvg N (fun σ => ‖G σ‖ ^ q) ^ (1 / q) + ε := by
  have hp1 : (1 : ℝ) ≤ p := by linarith
  set c1 := (p - 1) ^ p * (p * M ^ (p - 1)) with hc1_def
  have hc1 : 0 ≤ c1 := mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (mul_nonneg (by linarith) (Real.rpow_nonneg hM0 _))
  set ε₀ := min (ε / (K + 1)) ((ε / 2) / (c1 + 1)) with hε₀
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  set C := T * A * (M ^ 2 + T * A) with hC
  have hC0 : 0 ≤ C := by positivity
  set R := max (max L M) (max 1 (C / ε₀ ^ 2)) with hR
  have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR0 : 0 < R := by linarith
  have hLR : L ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hMR : M ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hCR : C / ε₀ ^ 2 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨δ, hδ, H⟩ := pathAvg_rpow_stopped_le hp hR0.le T (ε := ε / 2) (by positivity)
  refine ⟨δ, hδ, fun S x₀ h hh hx₀ hamp hA hX G hG N hT => ?_⟩
  -- the tail term is at most `ε₀`
  have hsq : sqNorm (x₀, 0) ≤ M ^ 2 := by
    simp only [sqNorm, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) hx₀ 2
  have he : √(T * A * (sqNorm (x₀, 0) + T * A) / R ^ 2) ≤ ε₀ := by
    have h1 : T * A * (sqNorm (x₀, 0) + T * A) ≤ C := by
      have := mul_nonneg hT0 hA0
      rw [hC]; nlinarith
    have h2 : C ≤ ε₀ ^ 2 * R ^ 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε₀ ^ 2)).mp hCR
      nlinarith
    have h3 : T * A * (sqNorm (x₀, 0) + T * A) / R ^ 2 ≤ ε₀ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc √(T * A * (sqNorm (x₀, 0) + T * A) / R ^ 2) ≤ √(ε₀ ^ 2) := Real.sqrt_le_sqrt h3
      _ = ε₀ := Real.sqrt_sq hε₀.le
  set e := √(T * A * (sqNorm (x₀, 0) + T * A) / R ^ 2) with he_def
  have hKe : K * e ≤ ε :=
    mul_le_of_le_div_add_one hK hε (he.trans (min_le_left _ _))
  have hce : c1 * e ≤ ε / 2 :=
    mul_le_of_le_div_add_one hc1 (by positivity) (he.trans (min_le_right _ _))
  -- the `p`-th moment of the stopped `Y`
  have hY := H S x₀ h hh (hx₀.trans hMR) (fun σ _ => by
    obtain ⟨h1, h2, h3⟩ := hamp σ
    exact ⟨h1.trans hLR, h2.trans hLR, h3⟩) N hT
  have hXs := pathAvg_rpow_stopped_fst_le S h hR0 (x₀, 0) hA hp1 hX N T hT
  rw [← he_def] at hXs
  have hYp : pathAvg N (fun σ => ‖(S.stopped h R (x₀, 0) σ).1.2‖ ^ p) ≤
      (p - 1) ^ p * pathAvg N (fun σ => ‖(S.pos h (x₀, 0) σ).1‖ ^ p) + ε := by
    have hpp : 0 ≤ (p - 1) ^ p := Real.rpow_nonneg (by linarith) _
    have := mul_le_mul_of_nonneg_left hXs hpp
    have e1 : (p - 1) ^ p * (p * M ^ (p - 1) * e) = c1 * e := by rw [hc1_def]; ring
    nlinarith
  -- Hölder on the stopped walk, then the pairing closeness
  have hHo := abs_pathAvg_re_mul_conj_le hpq N (fun σ => (S.stopped h R (x₀, 0) σ).1.2) G
  have hmono := Real.rpow_le_rpow (pathAvg_nonneg N fun σ => Real.rpow_nonneg (norm_nonneg _) p)
    hYp (by positivity : (0 : ℝ) ≤ 1 / p)
  have hGq : 0 ≤ pathAvg N (fun σ => ‖G σ‖ ^ q) ^ (1 / q) :=
    Real.rpow_nonneg (pathAvg_nonneg N fun σ => Real.rpow_nonneg (norm_nonneg _) q) _
  have hcl := abs_pathAvg_pairing_sub_le S h hR0 (x₀, 0) hA G hK hG N T hT
  rw [← he_def] at hcl
  have htri := abs_sub_abs_le_abs_sub
    (pathAvg N fun σ => ((S.pos h (x₀, 0) σ).2 * conj (G σ)).re)
    (pathAvg N fun σ => ((S.stopped h R (x₀, 0) σ).1.2 * conj (G σ)).re)
  have := mul_le_mul_of_nonneg_right hmono hGq
  linarith

end MathlibExt.Probability.Martingale.BurkholderConformal
