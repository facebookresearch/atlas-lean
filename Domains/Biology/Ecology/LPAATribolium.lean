/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.FixedPointStability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability thresholds of the LPAA model of flour beetle populations

The LPAA model of a *Tribolium* population follows larvae $L$, pupae $P$, newly emerged (callow)
adults $A_1$ and mature adults $A_2$ in steps of two weeks:
$L' = b A_2 e^{-c_1 A_2}$, $P' = (1 - \mu_l) L$, $A_1' = (1 - \mu_p) P$ and
$A_2' = A_1 e^{-c_2 A_2} + (1 - \mu_a) A_2$ (`lpaaMap`), where $b$ is the fecundity,
$\mu_l, \mu_p, \mu_a$ are the larval, pupal and adult mortalities, and $c_1, c_2$ measure the
cannibalism of eggs and of callow adults by mature adults. Its inherent net reproductive number is
$R_0 = b (1 - \mu_l)(1 - \mu_p) / \mu_a$. This module proves that a box of states is mapped into
itself, that the extinction state is globally asymptotically stable for $R_0 < 1$ and unstable for
$R_0 > 1$, that for $R_0 > 1$ the model has exactly one positive equilibrium, with explicit
coordinates, and that this equilibrium is locally asymptotically stable on a range of $R_0$.

## Main definitions

* `lpaaMap`: one step of the LPAA model, on states $(L, P, A_1, A_2) \in \mathbb R^4$.

## Main results

* `mapsTo_lpaaMap`: with $\hat L = b / (e c_1)$, the nonnegative states with $L \le \hat L$,
  $P \le (1 - \mu_l) \hat L$, $A_1 \le \hat A_1 = (1 - \mu_p)(1 - \mu_l) \hat L$ and
  $A_2 \le \hat A_1 / \mu_a + K$, for any $K \ge 0$, are mapped into themselves.
* `lpaaMap_extinction`: if $R_0 < 1$, the extinction state $0$ is locally asymptotically stable
  and attracts every orbit from the nonnegative orthant; if $R_0 > 1$, it is not Lyapunov stable.
* `lpaaMap_eq_self_iff`: for $R_0 > 1$, the fixed points of the model are $0$ and one state $E^*$
  with positive coordinates, $A_2^* = \ln R_0 / (c_1 + c_2)$, $A_1^* = \mu_a A_2^* e^{c_2 A_2^*}$,
  $L^* = b A_2^* e^{-c_1 A_2^*}$ and $P^* = (1 - \mu_l) L^*$.
* `isLocallyAsymptoticallyStableOn_lpaaMap`: $E^*$ is locally asymptotically stable when
  $1 < R_0 < \min\{\exp(1 + c_2/c_1), \exp(((1 - \mu_a)/\mu_a)(1 + c_1/c_2))\}$.

## Implementation notes

* States are vectors `Fin 4 → ℝ` in the order $(L, P, A_1, A_2)$, with the distance of the largest
  coordinate difference. Stability is `MathlibExt.Dynamics.FixedPointStability`'s, relative to the
  nonnegative orthant for the extinction state and to all states for $E^*$.
* For $R_0 < 1$ the proof bounds the model from above by its linearization at $0$ and uses a
  positive linear function $V$ with $V(\text{next state}) \le \rho V$ for some $\rho < 1$; for
  $R_0 > 1$ a positive linear function grows by a factor $\sigma > 1$ near $0$. At $E^*$ the
  linearization is a nonnegative matrix on the stated range, and a weighted largest-coordinate
  distance contracts by a factor $k < 1$ near $E^*$; no Perron–Frobenius or Jury criterion is used.
* Not stated here: the global stability of $E^*$ (the source's Theorem 7.1) and the numerical
  bifurcation results of the source's Sections 7 and 8.

## References

* S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, "Dynamics of an LPAA model for
  *Tribolium* growth: insights into population chaos", arXiv:2411.14603 (2024), Section 2,
  Lemma 4.1, Theorems 5.1 and 6.1.
* S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, *SIAM Journal on Applied
  Mathematics* 84 (2024), 2300–2320 (not read).
-/

@[expose] public section

namespace Domains.Biology.Ecology.LPAATribolium

open Real Filter Topology Set Function
open MathlibExt.Dynamics.FixedPointStability

/-- **The LPAA model of flour beetle populations.** For a fecundity $b$, larval, pupal and adult
mortalities $\mu_l, \mu_p, \mu_a$ and cannibalism coefficients $c_1, c_2$, one two-week step of the
model sends a state $(L, P, A_1, A_2)$ of larvae, pupae, callow adults and mature adults to

$$\big(b A_2 e^{-c_1 A_2},\ (1 - \mu_l) L,\ (1 - \mu_p) P,\
A_1 e^{-c_2 A_2} + (1 - \mu_a) A_2\big).$$

Source: S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, arXiv:2411.14603 (2024),
Section 2, the LPAA model (2.1), which is stated there for $b > 0$, mortalities in $(0, 1)$ and
$c_1, c_2 > 0$; here the parameters are any real numbers. -/
noncomputable def lpaaMap (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![b * x 3 * exp (-(c₁ * x 3)), (1 - μl) * x 0, (1 - μp) * x 1,
    x 2 * exp (-(c₂ * x 3)) + (1 - μa) * x 3]

variable {b μl μp μa c₁ c₂ : ℝ}

private theorem lpaaMap_apply_zero (x : Fin 4 → ℝ) :
    lpaaMap b μl μp μa c₁ c₂ x 0 = b * x 3 * exp (-(c₁ * x 3)) := rfl

private theorem lpaaMap_apply_one (x : Fin 4 → ℝ) :
    lpaaMap b μl μp μa c₁ c₂ x 1 = (1 - μl) * x 0 := rfl

private theorem lpaaMap_apply_two (x : Fin 4 → ℝ) :
    lpaaMap b μl μp μa c₁ c₂ x 2 = (1 - μp) * x 1 := rfl

private theorem lpaaMap_apply_three (x : Fin 4 → ℝ) :
    lpaaMap b μl μp μa c₁ c₂ x 3 = x 2 * exp (-(c₂ * x 3)) + (1 - μa) * x 3 := rfl

-- `s e^{-cs} ≤ 1 / (e c)` for every real `s` and `c > 0`.
private theorem mul_exp_neg_le {c s : ℝ} (hc : 0 < c) : s * exp (-(c * s)) ≤ 1 / (exp 1 * c) := by
  have h := add_one_le_exp (c * s - 1)
  have h2 : c * s * exp (-(c * s)) ≤ exp (-1) := by
    calc c * s * exp (-(c * s)) ≤ exp (c * s - 1) * exp (-(c * s)) :=
          mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ = exp (-1) := by rw [← exp_add]; ring_nf
  rw [le_div_iff₀ (by positivity)]
  calc s * exp (-(c * s)) * (exp 1 * c) = c * s * exp (-(c * s)) * exp 1 := by ring
    _ ≤ exp (-1) * exp 1 := mul_le_mul_of_nonneg_right h2 (exp_pos 1).le
    _ = 1 := by rw [← exp_add]; simp

-- The nonnegative orthant is mapped into itself.
private theorem lpaaMap_nonneg (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa : μa ≤ 1)
    {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) : ∀ i, 0 ≤ lpaaMap b μl μp μa c₁ c₂ x i := by
  intro i
  fin_cases i
  · exact mul_nonneg (mul_nonneg hb (hx 3)) (exp_pos _).le
  · exact mul_nonneg (by linarith) (hx 0)
  · exact mul_nonneg (by linarith) (hx 1)
  · exact add_nonneg (mul_nonneg (hx 2) (exp_pos _).le) (mul_nonneg (by linarith) (hx 3))

/-- **A box of states is mapped into itself by the LPAA model.** Let $b \ge 0$,
$\mu_l, \mu_p \le 1$, $0 < \mu_a \le 1$, $c_1 > 0$, $c_2 \ge 0$ and $K \ge 0$, and let
$\hat L = b / (e c_1)$, $\hat P = (1 - \mu_l) \hat L$ and $\hat A_1 = (1 - \mu_p) \hat P$. Then one
step of the LPAA model (`lpaaMap`) maps the set of states $(L, P, A_1, A_2)$ with nonnegative
coordinates, $L \le \hat L$, $P \le \hat P$, $A_1 \le \hat A_1$ and $A_2 \le \hat A_1 / \mu_a + K$
into itself. For $K = A_2(0)$ this set is the region $\Omega$ of the source, which contains the
initial state when its first three coordinates satisfy the bounds.

Source: S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, arXiv:2411.14603 (2024),
Lemma 4.1, which states that the region $\Omega$ with $K = A_2(0)$ is positively invariant for
$b > 0$, mortalities in $(0, 1)$ and $c_1, c_2 > 0$; here $K$ is any nonnegative number. -/
theorem mapsTo_lpaaMap {K : ℝ} (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa : 0 < μa)
    (hμa₁ : μa ≤ 1) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hK : 0 ≤ K) :
    MapsTo (lpaaMap b μl μp μa c₁ c₂)
      {x | (∀ i, 0 ≤ x i) ∧ x 0 ≤ b / (exp 1 * c₁) ∧ x 1 ≤ (1 - μl) * (b / (exp 1 * c₁)) ∧
        x 2 ≤ (1 - μp) * ((1 - μl) * (b / (exp 1 * c₁))) ∧
        x 3 ≤ (1 - μp) * ((1 - μl) * (b / (exp 1 * c₁))) / μa + K}
      {x | (∀ i, 0 ≤ x i) ∧ x 0 ≤ b / (exp 1 * c₁) ∧ x 1 ≤ (1 - μl) * (b / (exp 1 * c₁)) ∧
        x 2 ≤ (1 - μp) * ((1 - μl) * (b / (exp 1 * c₁))) ∧
        x 3 ≤ (1 - μp) * ((1 - μl) * (b / (exp 1 * c₁))) / μa + K} := by
  rintro x ⟨hx, h0, h1, h2, h3⟩
  refine ⟨lpaaMap_nonneg hb hμl hμp hμa₁ hx, ?_, ?_, ?_, ?_⟩
  · rw [lpaaMap_apply_zero]
    calc b * x 3 * exp (-(c₁ * x 3)) = b * (x 3 * exp (-(c₁ * x 3))) := by ring
      _ ≤ b * (1 / (exp 1 * c₁)) := mul_le_mul_of_nonneg_left (mul_exp_neg_le hc₁) hb
      _ = b / (exp 1 * c₁) := by ring
  · rw [lpaaMap_apply_one]
    exact mul_le_mul_of_nonneg_left h0 (by linarith)
  · rw [lpaaMap_apply_two]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  · rw [lpaaMap_apply_three]
    set A := (1 - μp) * ((1 - μl) * (b / (exp 1 * c₁)))
    have he : exp (-(c₂ * x 3)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hx 3])
    have h2' : x 2 * exp (-(c₂ * x 3)) ≤ A := (mul_le_of_le_one_right (hx 2) he).trans h2
    have h3' : (1 - μa) * x 3 ≤ (1 - μa) * (A / μa + K) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have hid : A + (1 - μa) * (A / μa + K) = A / μa + K - μa * K := by
      field_simp
      ring
    nlinarith [mul_nonneg hμa.le hK]

-- Near `1` from below, a continuous function exceeds a bound it exceeds at `1`.
private theorem exists_lt_one_of_lt {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : C < g 1) :
    ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ C < g ρ := by
  have h1 : ∀ᶠ ρ in 𝓝 (1 : ℝ), C < g ρ := (hg.tendsto 1).eventually (lt_mem_nhds hC)
  obtain ⟨ρ, hρ, hρ'⟩ :=
    ((h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  exact ⟨ρ, hρ'.1, hρ'.2, hρ⟩

-- Near `1` from above, a continuous function stays below a bound it is below at `1`.
private theorem exists_one_lt_of_lt {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : g 1 < C) :
    ∃ σ, 1 < σ ∧ g σ < C := by
  have h1 : ∀ᶠ σ in 𝓝 (1 : ℝ), g σ < C := (hg.tendsto 1).eventually (gt_mem_nhds hC)
  obtain ⟨σ, hσ, hσ'⟩ :=
    ((h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num))).exists
  exact ⟨σ, hσ'.1, hσ⟩

-- The largest coordinate of a vector.
private theorem norm_le_of_forall_le {x : Fin 4 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |x i| ≤ r) : ‖x‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun i => by rw [Real.norm_eq_abs]; exact h i

private theorem abs_le_norm (x : Fin 4 → ℝ) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i

-- A linear function of the four coordinates.
private noncomputable def lin (a₀ a₁ a₂ a₃ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  a₀ * x 0 + a₁ * x 1 + a₂ * x 2 + a₃ * x 3

private theorem lin_le_mul_norm {a₀ a₁ a₂ a₃ : ℝ} (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂)
    (h₃ : 0 ≤ a₃) (x : Fin 4 → ℝ) : lin a₀ a₁ a₂ a₃ x ≤ (a₀ + a₁ + a₂ + a₃) * ‖x‖ := by
  have e₀ := mul_le_mul_of_nonneg_left ((le_abs_self (x 0)).trans (abs_le_norm x 0)) h₀
  have e₁ := mul_le_mul_of_nonneg_left ((le_abs_self (x 1)).trans (abs_le_norm x 1)) h₁
  have e₂ := mul_le_mul_of_nonneg_left ((le_abs_self (x 2)).trans (abs_le_norm x 2)) h₂
  have e₃ := mul_le_mul_of_nonneg_left ((le_abs_self (x 3)).trans (abs_le_norm x 3)) h₃
  simp only [lin]
  linarith

private theorem mul_norm_le_lin {a₀ a₁ a₂ a₃ m : ℝ} (hm : 0 < m) (h₀ : m ≤ a₀) (h₁ : m ≤ a₁)
    (h₂ : m ≤ a₂) (h₃ : m ≤ a₃) {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    m * ‖x‖ ≤ lin a₀ a₁ a₂ a₃ x := by
  have p₀ := mul_le_mul_of_nonneg_right h₀ (hx 0)
  have p₁ := mul_le_mul_of_nonneg_right h₁ (hx 1)
  have p₂ := mul_le_mul_of_nonneg_right h₂ (hx 2)
  have p₃ := mul_le_mul_of_nonneg_right h₃ (hx 3)
  have q₀ := mul_nonneg hm.le (hx 0)
  have q₁ := mul_nonneg hm.le (hx 1)
  have q₂ := mul_nonneg hm.le (hx 2)
  have q₃ := mul_nonneg hm.le (hx 3)
  have hlin : 0 ≤ lin a₀ a₁ a₂ a₃ x := by simp only [lin]; linarith
  rw [← le_div_iff₀' hm]
  refine norm_le_of_forall_le (div_nonneg hlin hm.le) fun i => ?_
  rw [abs_of_nonneg (hx i), le_div_iff₀' hm]
  simp only [lin]
  fin_cases i <;> simp <;> linarith

-- The extinction state for `b (1 - μl) (1 - μp) < μa`.
private theorem extinction_stable (hb : 0 ≤ b) (hμl : μl < 1) (hμp : μp < 1) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hβ : b * ((1 - μl) * (1 - μp)) < μa) :
    IsLocallyAsymptoticallyStableOn (lpaaMap b μl μp μa c₁ c₂) {x | ∀ i, 0 ≤ x i} 0 ∧
      ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i},
        Tendsto (fun n : ℕ => (lpaaMap b μl μp μa c₁ c₂)^[n] y) atTop (𝓝 0) := by
  obtain ⟨q, hqdef⟩ : ∃ q, q = (1 - μl) * (1 - μp) := ⟨_, rfl⟩
  have hq : 0 < q := hqdef ▸ mul_pos (by linarith) (by linarith)
  rw [← hqdef] at hβ
  have hμp' : 0 < 1 - μp := by linarith
  have hg1 : b * q < (fun s : ℝ => s ^ 3 * (s - 1 + μa)) 1 := by
    change b * q < (1 : ℝ) ^ 3 * (1 - 1 + μa)
    linarith
  obtain ⟨ρ, hρ0, hρ1, hρβ⟩ :=
    exists_lt_one_of_lt (g := fun s : ℝ => s ^ 3 * (s - 1 + μa)) (by fun_prop) hg1
  have hS : ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}, ∀ n : ℕ,
      (lpaaMap b μl μp μa c₁ c₂)^[n] y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} :=
    fun y hy n => (MapsTo.iterate (fun x hx => lpaaMap_nonneg hb hμl.le hμp.le hμa₁ hx) n) hy
  -- `V = lin q (ρ (1 - μp)) ρ² ρ³` contracts by `ρ` on the orthant.
  have hV : ∀ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) →
      lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) (lpaaMap b μl μp μa c₁ c₂ x) ≤
        ρ * lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) x := by
    intro x hx
    simp only [lin, lpaaMap_apply_zero, lpaaMap_apply_one, lpaaMap_apply_two,
      lpaaMap_apply_three]
    have he₁ : exp (-(c₁ * x 3)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hx 3])
    have he₂ : exp (-(c₂ * x 3)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hx 3])
    have h1 : q * (b * x 3 * exp (-(c₁ * x 3))) ≤ q * (b * x 3) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg hb (hx 3)) he₁) hq.le
    have h2 : ρ ^ 3 * (x 2 * exp (-(c₂ * x 3))) ≤ ρ ^ 3 * x 2 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hx 2) he₂) (by positivity)
    have h3 : (b * q + ρ ^ 3 * (1 - μa)) * x 3 ≤ ρ ^ 4 * x 3 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (hx 3)
    have hq' : ρ * (1 - μp) * ((1 - μl) * x 0) = ρ * q * x 0 := by rw [hqdef]; ring
    nlinarith
  obtain ⟨m, hmdef⟩ : ∃ m, m = min (min q (ρ * (1 - μp))) (min (ρ ^ 2) (ρ ^ 3)) := ⟨_, rfl⟩
  have hm : 0 < m := hmdef ▸ lt_min (lt_min hq (by positivity))
    (lt_min (by positivity) (by positivity))
  have hm₀ : m ≤ q := hmdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hm₁ : m ≤ ρ * (1 - μp) := hmdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hm₂ : m ≤ ρ ^ 2 := hmdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : m ≤ ρ ^ 3 := hmdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M, hMdef⟩ : ∃ M, M = q + ρ * (1 - μp) + ρ ^ 2 + ρ ^ 3 := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; positivity
  have hbound : ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}, ∀ n : ℕ,
      ‖(lpaaMap b μl μp μa c₁ c₂)^[n] y‖ ≤ M / m * ρ ^ n * ‖y‖ := by
    intro y hy n
    have hiter : lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) ((lpaaMap b μl μp μa c₁ c₂)^[n] y) ≤
        ρ ^ n * lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) y := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply']
        calc _ ≤ ρ * lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) ((lpaaMap b μl μp μa c₁ c₂)^[n] y) :=
              hV _ (hS y hy n)
          _ ≤ ρ * (ρ ^ n * lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) y) :=
              mul_le_mul_of_nonneg_left ih hρ0.le
          _ = ρ ^ (n + 1) * lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) y := by ring
    have hlow := mul_norm_le_lin hm hm₀ hm₁ hm₂ hm₃ (hS y hy n)
    have hup := lin_le_mul_norm (a₀ := q) (a₁ := ρ * (1 - μp)) (a₂ := ρ ^ 2) (a₃ := ρ ^ 3) hq.le
      (by positivity) (by positivity) (by positivity) y
    rw [← hMdef] at hup
    have key : m * ‖(lpaaMap b μl μp μa c₁ c₂)^[n] y‖ ≤ M * ρ ^ n * ‖y‖ := by
      calc _ ≤ ρ ^ n * lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) y := hlow.trans hiter
        _ ≤ ρ ^ n * (M * ‖y‖) := mul_le_mul_of_nonneg_left hup (by positivity)
        _ = M * ρ ^ n * ‖y‖ := by ring
    calc ‖(lpaaMap b μl μp μa c₁ c₂)^[n] y‖
        = m * ‖(lpaaMap b μl μp μa c₁ c₂)^[n] y‖ / m := by field_simp
      _ ≤ M * ρ ^ n * ‖y‖ / m := by gcongr
      _ = M / m * ρ ^ n * ‖y‖ := by ring
  have hlim : ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i},
      Tendsto (fun n : ℕ => (lpaaMap b μl μp μa c₁ c₂)^[n] y) atTop (𝓝 0) := by
    intro y hy
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have : Tendsto (fun n : ℕ => M / m * ρ ^ n * ‖y‖) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (M / m)).mul_const
        ‖y‖
    exact squeeze_zero (fun n => norm_nonneg _) (hbound y hy) this
  refine ⟨⟨fun ε hε => ⟨ε * m / M, by positivity, fun y hy hdist n => ?_⟩,
    ⟨1, one_pos, fun y hy _ => hlim y hy⟩⟩, hlim⟩
  rw [dist_zero_right] at hdist ⊢
  have hpow : ρ ^ n ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  calc ‖(lpaaMap b μl μp μa c₁ c₂)^[n] y‖ ≤ M / m * ρ ^ n * ‖y‖ := hbound y hy n
    _ ≤ M / m * 1 * ‖y‖ := by gcongr
    _ < M / m * 1 * (ε * m / M) := by gcongr
    _ = ε := by field_simp

-- The extinction state for `b (1 - μl) (1 - μp) > μa`.
private theorem extinction_unstable (hb : 0 ≤ b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hμa₁ : μa ≤ 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hβ : μa < b * ((1 - μl) * (1 - μp))) :
    ¬ IsLyapunovStableOn (lpaaMap b μl μp μa c₁ c₂) {x | ∀ i, 0 ≤ x i} 0 := by
  obtain ⟨q, hqdef⟩ : ∃ q, q = (1 - μl) * (1 - μp) := ⟨_, rfl⟩
  have hq : 0 < q := hqdef ▸ mul_pos (by linarith) (by linarith)
  rw [← hqdef] at hβ
  have hμp' : 0 < 1 - μp := by linarith
  have hS : ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}, ∀ n : ℕ,
      (lpaaMap b μl μp μa c₁ c₂)^[n] y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} :=
    fun y hy n => (MapsTo.iterate (fun x hx => lpaaMap_nonneg hb hμl.le hμp.le hμa₁ hx) n) hy
  have hg1 : (fun s : ℝ => s ^ 3 * (s - 1 + μa)) 1 < b * q := by
    change (1 : ℝ) ^ 3 * (1 - 1 + μa) < b * q
    linarith
  obtain ⟨σ, hσ1, hσβ⟩ :=
    exists_one_lt_of_lt (g := fun s : ℝ => s ^ 3 * (s - 1 + μa)) (by fun_prop) hg1
  obtain ⟨γ, hγdef⟩ : ∃ γ, γ = σ ^ 3 * (σ - 1 + μa) := ⟨_, rfl⟩
  rw [← hγdef] at hσβ
  have hγ : 0 < γ := hγdef ▸ mul_pos (pow_pos (by linarith) 3) (by linarith)
  have hbq : 0 < b * q := hγ.trans hσβ
  obtain ⟨η, hηdef⟩ : ∃ η, η = log (b * q / γ) / (c₁ + c₂ + 1) := ⟨_, rfl⟩
  have hlog : 0 < log (b * q / γ) := log_pos ((one_lt_div hγ).2 hσβ)
  have hη : 0 < η := hηdef ▸ div_pos hlog (by linarith)
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = exp (-(c₂ * η)) := ⟨_, rfl⟩
  have hκpos : 0 < κ := hκdef ▸ exp_pos _
  have hκ : γ ≤ b * q * exp (-(c₁ * η)) * κ := by
    have hle : (c₁ + c₂) * η ≤ log (b * q / γ) := by
      rw [hηdef, mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have hexp : γ / (b * q) ≤ exp (-((c₁ + c₂) * η)) := by
      rw [show γ / (b * q) = exp (-log (b * q / γ)) by
        rw [exp_neg, exp_log (div_pos hbq hγ), inv_div]]
      exact exp_le_exp.2 (by linarith)
    rw [hκdef, mul_assoc, ← exp_add, show -(c₁ * η) + -(c₂ * η) = -((c₁ + c₂) * η) by ring]
    rwa [div_le_iff₀' hbq] at hexp
  -- `W = lin (q κ) (σ (1 - μp) κ) (σ² κ) σ³` grows by `σ` while `A₂ ≤ η`.
  have hW : ∀ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) → x 3 ≤ η →
      σ * lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3) x ≤
        lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3) (lpaaMap b μl μp μa c₁ c₂ x) := by
    intro x hx hx3
    simp only [lin, lpaaMap_apply_zero, lpaaMap_apply_one, lpaaMap_apply_two,
      lpaaMap_apply_three]
    have hle1 : exp (-(c₁ * η)) ≤ exp (-(c₁ * x 3)) := exp_le_exp.2 (by nlinarith)
    have hle2 : κ ≤ exp (-(c₂ * x 3)) := hκdef ▸ exp_le_exp.2 (by nlinarith)
    have h1 : q * κ * (b * x 3 * exp (-(c₁ * η))) ≤ q * κ * (b * x 3 * exp (-(c₁ * x 3))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 (mul_nonneg hb (hx 3)))
        (by positivity)
    have h2 : σ ^ 3 * (x 2 * κ) ≤ σ ^ 3 * (x 2 * exp (-(c₂ * x 3))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle2 (hx 2)) (by positivity)
    have h3 : σ ^ 4 * x 3 ≤ (b * q * exp (-(c₁ * η)) * κ + σ ^ 3 * (1 - μa)) * x 3 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (hx 3)
    have hq' : σ * (1 - μp) * κ * ((1 - μl) * x 0) = σ * (q * κ * x 0) := by rw [hqdef]; ring
    nlinarith
  refine not_isLyapunovStableOn_of_escape hη fun δ hδ => ?_
  obtain ⟨t, htdef⟩ : ∃ t, t = min δ η / 2 := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; positivity
  have htδ : t < δ := by
    have := min_le_left δ η
    rw [htdef]; linarith
  have hyS : (fun _ => t : Fin 4 → ℝ) ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} := fun _ => ht.le
  refine ⟨fun _ => t, hyS, ?_, ?_⟩
  · rw [dist_zero_right, pi_norm_const, Real.norm_eq_abs, abs_of_pos ht]
    exact htδ
  · by_contra hcon
    push Not at hcon
    have hgrow : ∀ n : ℕ, σ ^ n * lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3)
        (fun _ => t) ≤ lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3)
          ((lpaaMap b μl μp μa c₁ c₂)^[n] (fun _ => t)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply']
        have hn3 : ((lpaaMap b μl μp μa c₁ c₂)^[n] (fun _ => t)) 3 ≤ η := by
          have := hcon n
          rw [dist_zero_right] at this
          exact ((le_abs_self _).trans (abs_le_norm _ 3)).trans this.le
        calc _ = σ * (σ ^ n * lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3)
              (fun _ => t)) := by ring
          _ ≤ σ * lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3)
              ((lpaaMap b μl μp μa c₁ c₂)^[n] (fun _ => t)) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ _ := hW _ (hS _ hyS n) hn3
    have hWy : 0 < lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3) (fun _ => t) := by
      simp only [lin]
      positivity
    obtain ⟨Ws, hWsdef⟩ : ∃ Ws, Ws = q * κ + σ * (1 - μp) * κ + σ ^ 2 * κ + σ ^ 3 := ⟨_, rfl⟩
    have hWs : 0 ≤ Ws := by rw [hWsdef]; positivity
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
      (Ws * η / lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3) (fun _ => t)) hσ1
    have h1 := hgrow n
    have h2 := lin_le_mul_norm (a₀ := q * κ) (a₁ := σ * (1 - μp) * κ) (a₂ := σ ^ 2 * κ)
      (a₃ := σ ^ 3) (by positivity) (by positivity) (by positivity) (by positivity)
      ((lpaaMap b μl μp μa c₁ c₂)^[n] (fun _ => t))
    rw [← hWsdef] at h2
    have h3 := hcon n
    rw [dist_zero_right] at h3
    rw [div_lt_iff₀ hWy] at hn
    nlinarith [mul_le_mul_of_nonneg_left h3.le hWs]

/-- **Extinction threshold of the LPAA model.** Let $b \ge 0$, $\mu_l, \mu_p < 1$,
$0 < \mu_a \le 1$ and $c_1, c_2 \ge 0$, let $R_0 = b (1 - \mu_l)(1 - \mu_p) / \mu_a$, and let $S$
be the set of states with nonnegative coordinates. For one step of the LPAA model (`lpaaMap`) and
the extinction state $0$:

1. if $R_0 < 1$, then $0$ is locally asymptotically stable relative to $S$, and every orbit that
   starts in $S$ tends to $0$;
2. if $R_0 > 1$, then $0$ is not Lyapunov stable relative to $S$.

Source: S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, arXiv:2411.14603 (2024),
Theorem 5.1, which states that the extinction equilibrium is locally and globally asymptotically
stable when $R_0 < 1$ and unstable when $R_0 > 1$, for $b > 0$, mortalities in $(0, 1)$ and
$c_1, c_2 > 0$. The proof is derived here, with explicit linear functions in place of the
Perron–Frobenius theorem. -/
theorem lpaaMap_extinction {R₀ : ℝ} (hb : 0 ≤ b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hμa₁ : μa ≤ 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hR₀ : R₀ = b * (1 - μl) * (1 - μp) / μa) :
    (R₀ < 1 → IsLocallyAsymptoticallyStableOn (lpaaMap b μl μp μa c₁ c₂) {x | ∀ i, 0 ≤ x i} 0 ∧
      ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i},
        Tendsto (fun n : ℕ => (lpaaMap b μl μp μa c₁ c₂)^[n] y) atTop (𝓝 0)) ∧
    (1 < R₀ → ¬ IsLyapunovStableOn (lpaaMap b μl μp μa c₁ c₂) {x | ∀ i, 0 ≤ x i} 0) := by
  have hRq : R₀ * μa = b * ((1 - μl) * (1 - μp)) := by rw [hR₀]; field_simp
  refine ⟨fun hR => extinction_stable hb hμl hμp hμa₁ hc₁ hc₂ (by nlinarith),
    fun hR => extinction_unstable hb hμl hμp hμa hμa₁ hc₁ hc₂ (by nlinarith)⟩

/-- **The positive equilibrium of the LPAA model.** Let $b > 0$, $\mu_l < 1$, $\mu_a > 0$ and
$c_1 + c_2 > 0$, let $R_0 = b (1 - \mu_l)(1 - \mu_p) / \mu_a$ with $R_0 > 1$, let
$A_2^* = \ln R_0 / (c_1 + c_2)$, and let $E^* = (L^*, P^*, A_1^*, A_2^*)$ with
$L^* = b A_2^* e^{-c_1 A_2^*}$, $P^* = (1 - \mu_l) L^*$ and $A_1^* = \mu_a A_2^* e^{c_2 A_2^*}$.
Then:

1. a state $x \in \mathbb R^4$ is a fixed point of one step of the LPAA model (`lpaaMap`) if and
   only if $x = 0$ or $x = E^*$;
2. every coordinate of $E^*$ is positive.

Source: S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, arXiv:2411.14603 (2024),
Section 7, which states that for $R_0 > 1$ the positive steady state exists, is unique and has
$A_2^* = \ln R_0 / (c_1 + c_2)$, for $b > 0$, mortalities in $(0, 1)$ and $c_1, c_2 > 0$. The
other coordinates and the list of all fixed points are derived here. -/
theorem lpaaMap_eq_self_iff {R₀ a : ℝ} (hb : 0 < b) (hμl : μl < 1) (hμa : 0 < μa)
    (hc : 0 < c₁ + c₂) (hR₀ : R₀ = b * (1 - μl) * (1 - μp) / μa) (hR : 1 < R₀)
    (ha : a = log R₀ / (c₁ + c₂)) :
    (∀ x : Fin 4 → ℝ, lpaaMap b μl μp μa c₁ c₂ x = x ↔
      x = 0 ∨ x = ![b * a * exp (-(c₁ * a)), (1 - μl) * (b * a * exp (-(c₁ * a))),
        μa * a * exp (c₂ * a), a]) ∧
    ∀ i, 0 < ![b * a * exp (-(c₁ * a)), (1 - μl) * (b * a * exp (-(c₁ * a))),
        μa * a * exp (c₂ * a), a] i := by
  have hR0 : 0 < R₀ := by linarith
  have ha0 : 0 < a := ha ▸ div_pos (log_pos hR) hc
  have hexp : exp ((c₁ + c₂) * a) = R₀ := by
    rw [ha, mul_div_cancel₀ _ hc.ne', exp_log hR0]
  have hbq : b * (1 - μl) * (1 - μp) = μa * R₀ := by rw [hR₀]; field_simp
  have hkey : (1 - μp) * ((1 - μl) * (b * a * exp (-(c₁ * a)))) = μa * a * exp (c₂ * a) := by
    have h : exp (c₂ * a) = R₀ * exp (-(c₁ * a)) := by
      rw [← hexp, ← exp_add]
      ring_nf
    rw [h]
    linear_combination (a * exp (-(c₁ * a))) * hbq
  refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, fun i => ?_⟩
  · have h0 : b * x 3 * exp (-(c₁ * x 3)) = x 0 := congrFun hx 0
    have h1 : (1 - μl) * x 0 = x 1 := congrFun hx 1
    have h2 : (1 - μp) * x 1 = x 2 := congrFun hx 2
    have h3 : x 2 * exp (-(c₂ * x 3)) + (1 - μa) * x 3 = x 3 := congrFun hx 3
    by_cases hx3 : x 3 = 0
    · left
      have e0 : x 0 = 0 := by rw [← h0, hx3]; ring
      have e1 : x 1 = 0 := by rw [← h1, e0]; ring
      have e2 : x 2 = 0 := by rw [← h2, e1]; ring
      funext i
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
      · exact hx3
    · right
      have e1 : μa * x 3 = x 2 * exp (-(c₂ * x 3)) := by linarith
      have e3 : μa * x 3 = b * (1 - μl) * (1 - μp) * exp (-((c₁ + c₂) * x 3)) * x 3 := by
        rw [e1, ← h2, ← h1, ← h0,
          show -((c₁ + c₂) * x 3) = -(c₁ * x 3) + -(c₂ * x 3) by ring, exp_add]
        ring
      have e4 : μa = μa * R₀ * exp (-((c₁ + c₂) * x 3)) := by
        rw [← hbq]
        exact mul_right_cancel₀ hx3 e3
      have e5 : exp ((c₁ + c₂) * x 3) = R₀ := by
        have h := e4
        rw [exp_neg] at h
        field_simp at h
        linarith
      have e6 : x 3 = a := by
        have h := congrArg log e5
        rw [log_exp] at h
        rw [ha, ← h]
        field_simp
      have e7 : x 2 = μa * a * exp (c₂ * a) := by
        rw [← e6]
        have hpos : 0 < exp (-(c₂ * x 3)) := exp_pos _
        have h : exp (c₂ * x 3) * exp (-(c₂ * x 3)) = 1 := by rw [← exp_add]; simp
        calc x 2 = x 2 * exp (-(c₂ * x 3)) * exp (c₂ * x 3) := by
              rw [mul_assoc, mul_comm (exp _), h, mul_one]
          _ = μa * x 3 * exp (c₂ * x 3) := by rw [e1]
      funext i
      fin_cases i
      · change x 0 = b * a * exp (-(c₁ * a))
        rw [← e6, h0]
      · change x 1 = (1 - μl) * (b * a * exp (-(c₁ * a)))
        rw [← e6, h0, h1]
      · exact e7
      · exact e6
  · rintro (rfl | rfl)
    · funext i
      fin_cases i <;> simp [lpaaMap]
    · funext i
      fin_cases i
      · rfl
      · rfl
      · exact hkey
      · change μa * a * exp (c₂ * a) * exp (-(c₂ * a)) + (1 - μa) * a = a
        rw [mul_assoc, ← exp_add]
        simp only [add_neg_cancel, exp_zero]
        ring
  · fin_cases i
    · change 0 < b * a * exp (-(c₁ * a))
      positivity
    · change 0 < (1 - μl) * (b * a * exp (-(c₁ * a)))
      exact mul_pos (by linarith) (by positivity)
    · change 0 < μa * a * exp (c₂ * a)
      positivity
    · exact ha0

-- A weighted contraction near a point gives local asymptotic stability.
private theorem isLocallyAsymptoticallyStableOn_of_weighted {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {E u : Fin 4 → ℝ} {k r umin umax : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hr : 0 < r)
    (humin : 0 < umin) (hu : ∀ j, umin ≤ u j) (hu' : ∀ j, u j ≤ umax)
    (h : ∀ y : Fin 4 → ℝ, ∀ m : ℝ, 0 ≤ m → m ≤ r → (∀ j, |y j - E j| ≤ u j * m) →
      ∀ j, |f y j - E j| ≤ u j * (k * m)) :
    IsLocallyAsymptoticallyStableOn f univ E := by
  have humax : 0 < umax := humin.trans_le ((hu 0).trans (hu' 0))
  have hiter : ∀ y : Fin 4 → ℝ, ∀ m : ℝ, 0 ≤ m → m ≤ r → (∀ j, |y j - E j| ≤ u j * m) →
      ∀ n : ℕ, ∀ j, |f^[n] y j - E j| ≤ u j * (k ^ n * m) := by
    intro y m hm hmr hy n
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [iterate_succ_apply']
      have hkn : k ^ n * m ≤ r := (mul_le_of_le_one_left hm (pow_le_one₀ hk0 hk.le)).trans hmr
      intro j
      calc |f (f^[n] y) j - E j| ≤ u j * (k * (k ^ n * m)) :=
            h _ (k ^ n * m) (by positivity) hkn ih j
        _ = u j * (k ^ (n + 1) * m) := by ring
  have hdist : ∀ y : Fin 4 → ℝ, dist y E < umin * r → ∀ n : ℕ,
      dist (f^[n] y) E ≤ umax / umin * k ^ n * dist y E := by
    intro y hy n
    have hm : 0 ≤ dist y E / umin := div_nonneg dist_nonneg humin.le
    have hmr : dist y E / umin ≤ r := by rw [div_le_iff₀' humin]; exact hy.le
    have hyj : ∀ j, |y j - E j| ≤ u j * (dist y E / umin) := fun j => by
      have h1 : |y j - E j| ≤ dist y E := by
        rw [dist_eq_norm]
        exact abs_le_norm (y - E) j
      calc |y j - E j| ≤ dist y E := h1
        _ = umin * (dist y E / umin) := by field_simp
        _ ≤ u j * (dist y E / umin) := mul_le_mul_of_nonneg_right (hu j) hm
    have hn := hiter y _ hm hmr hyj n
    rw [dist_eq_norm]
    refine norm_le_of_forall_le (by positivity) fun j => ?_
    rw [Pi.sub_apply]
    calc |f^[n] y j - E j| ≤ u j * (k ^ n * (dist y E / umin)) := hn j
      _ ≤ umax * (k ^ n * (dist y E / umin)) :=
          mul_le_mul_of_nonneg_right (hu' j) (by positivity)
      _ = umax / umin * k ^ n * dist y E := by ring
  refine ⟨fun ε hε => ⟨min (umin * r) (ε * umin / umax), lt_min (by positivity) (by positivity),
    fun y _ hy n => ?_⟩, ⟨umin * r, by positivity, fun y _ hy => ?_⟩⟩
  · have hy1 : dist y E < umin * r := hy.trans_le (min_le_left _ _)
    have hy2 : dist y E < ε * umin / umax := hy.trans_le (min_le_right _ _)
    have hpow : k ^ n ≤ 1 := pow_le_one₀ hk0 hk.le
    calc dist (f^[n] y) E ≤ umax / umin * k ^ n * dist y E := hdist y hy1 n
      _ ≤ umax / umin * 1 * dist y E := by gcongr
      _ < umax / umin * 1 * (ε * umin / umax) := by gcongr
      _ = ε := by field_simp
  · rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => umax / umin * k ^ n * dist y E) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk).const_mul
        (umax / umin)).mul_const (dist y E)
    exact squeeze_zero (fun n => dist_nonneg) (hdist y hy) hlim

-- A difference controlled by a derivative bound.
private theorem abs_le_of_deriv_bound {g d ε s a m : ℝ} (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (h : |g - (s - a) * d| ≤ ε * |s - a|) (hs : |s - a| ≤ m) : |g| ≤ (d + ε) * m := by
  have habs : |(s - a) * d| = |s - a| * d := by rw [abs_mul, abs_of_nonneg hd]
  calc |g| = |(g - (s - a) * d) + (s - a) * d| := by congr 1; ring
    _ ≤ |g - (s - a) * d| + |(s - a) * d| := abs_add_le _ _
    _ ≤ (d + ε) * |s - a| := by rw [habs]; linarith
    _ ≤ (d + ε) * m := mul_le_mul_of_nonneg_left hs (by linarith)

-- A coordinate scaled by a nonnegative factor.
private theorem abs_mul_le_of_le {c z w v m : ℝ} (hc : 0 ≤ c) (hz : |z| ≤ w * m) (hm : 0 ≤ m)
    (hv : c * w ≤ v) : |c * z| ≤ v * m := by
  rw [abs_mul, abs_of_nonneg hc]
  calc c * |z| ≤ c * (w * m) := mul_le_mul_of_nonneg_left hz hc
    _ = c * w * m := by ring
    _ ≤ v * m := mul_le_mul_of_nonneg_right hv hm

-- The last coordinate: a product plus a difference controlled by a derivative bound.
private theorem abs_add_le_of_bounds {z e g s a m w eb d ε : ℝ} (hz : |z| ≤ w * m) (he0 : 0 < e)
    (he : e ≤ eb) (hd : 0 ≤ d) (hε : 0 ≤ ε) (h : |g - (s - a) * d| ≤ ε * |s - a|)
    (hs : |s - a| ≤ m) (hm : 0 ≤ m) (hw : 0 ≤ w) : |z * e + g| ≤ (w * eb + (d + ε)) * m := by
  have h1 : |z * e| ≤ w * m * eb := by
    rw [abs_mul, abs_of_pos he0]
    exact mul_le_mul hz he he0.le (by positivity)
  have h2 := abs_le_of_deriv_bound hd hε h hs
  calc |z * e + g| ≤ |z * e| + |g| := abs_add_le _ _
    _ ≤ w * m * eb + (d + ε) * m := add_le_add h1 h2
    _ = (w * eb + (d + ε)) * m := by ring

-- The bounds on `R₀` as bounds on `A₂* = ln R₀ / (c₁ + c₂)`.
private theorem bounds_of_lt_min {R₀ a : ℝ} (hμa : 0 < μa) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR : 1 < R₀) (hR' : R₀ < min (exp (1 + c₂ / c₁)) (exp ((1 - μa) / μa * (1 + c₁ / c₂))))
    (ha : a = log R₀ / (c₁ + c₂)) : c₁ * a < 1 ∧ c₂ * μa * a < 1 - μa := by
  have hR0 : 0 < R₀ := by linarith
  have hc : 0 < c₁ + c₂ := by linarith
  obtain ⟨hR1, hR2⟩ := lt_min_iff.1 hR'
  constructor
  · have h := log_lt_log hR0 hR1
    rw [log_exp] at h
    have h' : c₁ * log R₀ < c₁ * (1 + c₂ / c₁) := mul_lt_mul_of_pos_left h hc₁
    rw [mul_add, mul_div_cancel₀ _ hc₁.ne', mul_one] at h'
    rw [ha, mul_div_assoc', div_lt_one hc]
    linarith
  · have h := log_lt_log hR0 hR2
    rw [log_exp] at h
    have h' := mul_lt_mul_of_pos_left h (mul_pos hμa hc₂)
    have hid : μa * c₂ * ((1 - μa) / μa * (1 + c₁ / c₂)) = (1 - μa) * (c₁ + c₂) := by
      field_simp
      ring
    rw [hid] at h'
    rw [ha, show c₂ * μa * (log R₀ / (c₁ + c₂)) = μa * c₂ * log R₀ / (c₁ + c₂) by ring,
      div_lt_iff₀ hc]
    exact h'

/-- **Local stability threshold of the positive equilibrium of the LPAA model.** Let $b > 0$,
$\mu_l, \mu_p < 1$, $\mu_a > 0$ and $c_1, c_2 > 0$, let $R_0 = b (1 - \mu_l)(1 - \mu_p) / \mu_a$,
let $A_2^* = \ln R_0 / (c_1 + c_2)$, and let $E^* = (L^*, P^*, A_1^*, A_2^*)$ with
$L^* = b A_2^* e^{-c_1 A_2^*}$, $P^* = (1 - \mu_l) L^*$ and $A_1^* = \mu_a A_2^* e^{c_2 A_2^*}$, the
positive equilibrium of the LPAA model (`lpaaMap`). If

$$1 < R_0 < \min\Big\{\exp\Big(1 + \frac{c_2}{c_1}\Big),\
\exp\Big(\frac{1 - \mu_a}{\mu_a}\Big(1 + \frac{c_1}{c_2}\Big)\Big)\Big\},$$

then $E^*$ is locally asymptotically stable for one step of the model, relative to all states in
$\mathbb R^4$.

Source: S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, arXiv:2411.14603 (2024),
Theorem 6.1, which states this for $b > 0$, mortalities in $(0, 1)$ and $c_1, c_2 > 0$. The proof
is derived here: on this range the linearization at $E^*$ is a nonnegative matrix, and a weighted
largest-coordinate distance to $E^*$ contracts near $E^*$. -/
theorem isLocallyAsymptoticallyStableOn_lpaaMap {R₀ a : ℝ} (hb : 0 < b) (hμl : μl < 1)
    (hμp : μp < 1) (hμa : 0 < μa) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR₀ : R₀ = b * (1 - μl) * (1 - μp) / μa) (hR : 1 < R₀)
    (hR' : R₀ < min (exp (1 + c₂ / c₁)) (exp ((1 - μa) / μa * (1 + c₁ / c₂))))
    (ha : a = log R₀ / (c₁ + c₂)) :
    IsLocallyAsymptoticallyStableOn (lpaaMap b μl μp μa c₁ c₂) univ
      ![b * a * exp (-(c₁ * a)), (1 - μl) * (b * a * exp (-(c₁ * a))), μa * a * exp (c₂ * a),
        a] := by
  have hR0 : 0 < R₀ := by linarith
  have hc : 0 < c₁ + c₂ := by linarith
  have hlog : 0 < log R₀ := log_pos hR
  have ha0 : 0 < a := ha ▸ div_pos hlog hc
  have hexp : exp ((c₁ + c₂) * a) = R₀ := by
    rw [ha, mul_div_cancel₀ _ hc.ne', exp_log hR0]
  have hbq : b * (1 - μl) * (1 - μp) = μa * R₀ := by rw [hR₀]; field_simp
  obtain ⟨hca, hca2⟩ := bounds_of_lt_min hμa hc₁ hc₂ hR hR' ha
  -- The equilibrium and its identities.
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → ℝ, E = ![b * a * exp (-(c₁ * a)),
      (1 - μl) * (b * a * exp (-(c₁ * a))), μa * a * exp (c₂ * a), a] := ⟨_, rfl⟩
  rw [← hE]
  have hE0 : E 0 = b * a * exp (-(c₁ * a)) := by rw [hE]; rfl
  have hE1 : E 1 = (1 - μl) * E 0 := by rw [hE]; rfl
  have hE2 : E 2 = μa * a * exp (c₂ * a) := by rw [hE]; rfl
  have hE3 : E 3 = a := by rw [hE]; rfl
  have hE21 : E 2 = (1 - μp) * E 1 := by
    have h : exp (c₂ * a) = R₀ * exp (-(c₁ * a)) := by
      rw [← hexp, ← exp_add]
      ring_nf
    rw [hE2, hE1, hE0, h]
    linear_combination (-(a * exp (-(c₁ * a)))) * hbq
  have hE2e : E 2 * exp (-(c₂ * a)) = μa * a := by
    rw [hE2, mul_assoc, ← exp_add]
    simp
  -- The linearization: `d₁` and `d₄` are its two nonconstant entries.
  obtain ⟨d₁, hd₁def⟩ : ∃ d₁, d₁ = b * (1 - c₁ * a) * exp (-(c₁ * a)) := ⟨_, rfl⟩
  have hd₁ : 0 < d₁ := by
    rw [hd₁def]
    exact mul_pos (mul_pos hb (by linarith)) (exp_pos _)
  obtain ⟨d₄, hd₄def⟩ : ∃ d₄, d₄ = 1 - μa - c₂ * μa * a := ⟨_, rfl⟩
  have hd₄ : 0 < d₄ := by rw [hd₄def]; linarith
  have hg1 : (fun t : ℝ => t ^ 3 * (1 - c₁ * a)) 1 < 1 + c₂ * a := by
    change (1 : ℝ) ^ 3 * (1 - c₁ * a) < 1 + c₂ * a
    nlinarith
  obtain ⟨θ, hθ1, hθ⟩ :=
    exists_one_lt_of_lt (g := fun t : ℝ => t ^ 3 * (1 - c₁ * a)) (by fun_prop) hg1
  have hθ0 : 0 < θ := by linarith
  -- The weights.
  obtain ⟨q, hqdef⟩ : ∃ q, q = (1 - μl) * (1 - μp) := ⟨_, rfl⟩
  have hq : 0 < q := hqdef ▸ mul_pos (by linarith) (by linarith)
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → ℝ, u = ![θ * d₁, θ ^ 2 * (1 - μl) * d₁, θ ^ 3 * q * d₁, 1] :=
    ⟨_, rfl⟩
  have hu0 : u 0 = θ * d₁ := by rw [hu]; rfl
  have hu1 : u 1 = θ ^ 2 * (1 - μl) * d₁ := by rw [hu]; rfl
  have hu2 : u 2 = θ ^ 3 * q * d₁ := by rw [hu]; rfl
  have hu3 : u 3 = 1 := by rw [hu]; rfl
  have hu2e : u 2 * exp (-(c₂ * a)) = θ ^ 3 * μa * (1 - c₁ * a) := by
    have h : exp (-(c₁ * a)) * exp (-(c₂ * a)) * R₀ = 1 := by
      rw [← hexp, ← exp_add, ← exp_add]
      ring_nf
      exact exp_zero
    rw [hu2, hd₁def, hqdef]
    linear_combination (θ ^ 3 * (1 - c₁ * a) * exp (-(c₁ * a)) * exp (-(c₂ * a))) * hbq +
      θ ^ 3 * μa * (1 - c₁ * a) * h
  -- The contraction factor.
  obtain ⟨k₄, hk₄def⟩ : ∃ k₄, k₄ = θ ^ 3 * μa * (1 - c₁ * a) + d₄ := ⟨_, rfl⟩
  have hk₄ : k₄ < 1 := by
    rw [hk₄def, hd₄def]
    nlinarith
  obtain ⟨k, hkdef⟩ : ∃ k, k = (1 + max θ⁻¹ k₄) / 2 := ⟨_, rfl⟩
  have hθinv : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ1
  have hk1 : k < 1 := by
    rw [hkdef]
    have := max_lt hθinv hk₄
    linarith
  have hkθ : θ⁻¹ < k := by
    rw [hkdef]
    have := le_max_left θ⁻¹ k₄
    linarith
  have hkk₄ : k₄ < k := by
    rw [hkdef]
    have := le_max_right θ⁻¹ k₄
    linarith
  have hk0 : 0 ≤ k := (inv_pos.2 hθ0).le.trans hkθ.le
  have hθk : 1 < θ * k := by
    have := mul_lt_mul_of_pos_left hkθ hθ0
    rwa [mul_inv_cancel₀ hθ0.ne'] at this
  -- The slack for the nonlinear terms.
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁, ε₁ = (θ * k - 1) * d₁ := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := hε₁def ▸ mul_pos (by linarith) hd₁
  obtain ⟨ε₄, hε₄def⟩ : ∃ ε₄, ε₄ = (k - k₄) / 2 := ⟨_, rfl⟩
  have hε₄ : 0 < ε₄ := by rw [hε₄def]; linarith
  have hu2pos : 0 < u 2 := by rw [hu2]; positivity
  obtain ⟨ε₃, hε₃def⟩ : ∃ ε₃, ε₃ = (k - k₄) / (2 * u 2) := ⟨_, rfl⟩
  have hε₃ : 0 < ε₃ := by rw [hε₃def]; exact div_pos (by linarith) (by positivity)
  have hlin : ∀ c : ℝ, HasDerivAt (fun s : ℝ => -(c * s)) (-c) a := fun c => by
    have h := (hasDerivAt_id a).const_mul (-c)
    convert h using 1
    · funext s
      simp only [id]
      ring
    · ring
  have hd₁' : HasDerivAt (fun s => b * s * exp (-(c₁ * s))) d₁ a := by
    have h1 := ((hasDerivAt_id a).const_mul b).mul (hlin c₁).exp
    rw [hd₁def]
    exact h1.congr_deriv (by simp only [id]; ring)
  have hd₄' : HasDerivAt (fun s => E 2 * exp (-(c₂ * s)) + (1 - μa) * s) d₄ a := by
    have h1 := (((hlin c₂).exp).const_mul (E 2)).add ((hasDerivAt_id a).const_mul (1 - μa))
    rw [hd₄def]
    refine h1.congr_deriv ?_
    linear_combination (-c₂) * hE2e
  have hlo₁ := (hasDerivAt_iff_isLittleO.1 hd₁').def hε₁
  have hlo₄ := (hasDerivAt_iff_isLittleO.1 hd₄').def hε₄
  have hc3 : ∀ᶠ s in 𝓝 a, exp (-(c₂ * s)) < exp (-(c₂ * a)) + ε₃ :=
    ContinuousAt.eventually_lt (f := fun s => exp (-(c₂ * s)))
      (g := fun _ => exp (-(c₂ * a)) + ε₃) (by fun_prop) continuousAt_const (by linarith)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 ((hlo₁.and hlo₄).and hc3)
  -- The weighted contraction.
  refine isLocallyAsymptoticallyStableOn_of_weighted (u := u) (k := k) (r := η / 2)
    (umin := min (min (u 0) (u 1)) (min (u 2) (u 3))) (umax := u 0 + u 1 + u 2 + u 3) hk0 hk1
    (by positivity) ?_ ?_ ?_ ?_
  · have h0 : 0 < u 0 := by rw [hu0]; positivity
    have h1 : 0 < u 1 := by
      rw [hu1]
      exact mul_pos (mul_pos (by positivity) (by linarith)) hd₁
    have h3 : 0 < u 3 := by rw [hu3]; exact one_pos
    exact lt_min (lt_min h0 h1) (lt_min hu2pos h3)
  · intro j
    fin_cases j
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · have h0 : 0 ≤ u 0 := by rw [hu0]; positivity
    have h1 : 0 ≤ u 1 := by
      rw [hu1]
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) hd₁.le
    have h3 : 0 ≤ u 3 := by rw [hu3]; exact zero_le_one
    intro j
    fin_cases j
    · change u 0 ≤ u 0 + u 1 + u 2 + u 3
      linarith
    · change u 1 ≤ u 0 + u 1 + u 2 + u 3
      linarith
    · change u 2 ≤ u 0 + u 1 + u 2 + u 3
      linarith
    · change u 3 ≤ u 0 + u 1 + u 2 + u 3
      linarith
  · intro y m hm hmr hy
    have hy3 : |y 3 - a| ≤ m := by
      have := hy 3
      rwa [hE3, hu3, one_mul] at this
    have hyη : dist (y 3) a < η := by
      rw [Real.dist_eq]
      linarith
    obtain ⟨⟨P1, P4⟩, P3⟩ := hball hyη
    simp only [Real.norm_eq_abs, smul_eq_mul] at P1 P4
    intro j
    fin_cases j
    · change |lpaaMap b μl μp μa c₁ c₂ y 0 - E 0| ≤ u 0 * (k * m)
      rw [lpaaMap_apply_zero, hE0, hu0]
      calc _ ≤ (d₁ + ε₁) * m := abs_le_of_deriv_bound hd₁.le hε₁.le P1 hy3
        _ = θ * d₁ * (k * m) := by rw [hε₁def]; ring
    · change |lpaaMap b μl μp μa c₁ c₂ y 1 - E 1| ≤ u 1 * (k * m)
      rw [lpaaMap_apply_one, hE1, hu1, ← mul_sub]
      have h0 := hy 0
      rw [hu0] at h0
      have hv : (1 - μl) * (θ * d₁) ≤ θ ^ 2 * (1 - μl) * d₁ * k := by
        have hnn : 0 ≤ (1 - μl) * θ * d₁ := mul_nonneg (mul_nonneg (by linarith) hθ0.le) hd₁.le
        have := mul_le_mul_of_nonneg_left hθk.le hnn
        linarith
      calc _ ≤ θ ^ 2 * (1 - μl) * d₁ * k * m := abs_mul_le_of_le (by linarith) h0 hm hv
        _ = θ ^ 2 * (1 - μl) * d₁ * (k * m) := by ring
    · change |lpaaMap b μl μp μa c₁ c₂ y 2 - E 2| ≤ u 2 * (k * m)
      rw [lpaaMap_apply_two, hE21, hu2, ← mul_sub]
      have h1 := hy 1
      rw [hu1] at h1
      have hv : (1 - μp) * (θ ^ 2 * (1 - μl) * d₁) ≤ θ ^ 3 * q * d₁ * k := by
        have hnn : 0 ≤ θ ^ 2 * q * d₁ := mul_nonneg (mul_nonneg (by positivity) hq.le) hd₁.le
        have := mul_le_mul_of_nonneg_left hθk.le hnn
        have hid : (1 - μp) * (θ ^ 2 * (1 - μl) * d₁) = θ ^ 2 * q * d₁ := by rw [hqdef]; ring
        rw [hid]
        linarith
      calc _ ≤ θ ^ 3 * q * d₁ * k * m := abs_mul_le_of_le (by linarith) h1 hm hv
        _ = θ ^ 3 * q * d₁ * (k * m) := by ring
    · change |lpaaMap b μl μp μa c₁ c₂ y 3 - E 3| ≤ u 3 * (k * m)
      rw [lpaaMap_apply_three, hE3, hu3, one_mul]
      have h2 := hy 2
      have hsplit : y 2 * exp (-(c₂ * y 3)) + (1 - μa) * y 3 - a =
          (y 2 - E 2) * exp (-(c₂ * y 3)) +
            ((E 2 * exp (-(c₂ * y 3)) + (1 - μa) * y 3) -
              (E 2 * exp (-(c₂ * a)) + (1 - μa) * a)) := by
        rw [hE2e]
        ring
      have htot : u 2 * (exp (-(c₂ * a)) + ε₃) + (d₄ + ε₄) = k := by
        have h3 : u 2 * ε₃ = (k - k₄) / 2 := by
          rw [hε₃def]
          field_simp
        have h4 : u 2 * exp (-(c₂ * a)) + d₄ = k₄ := by rw [hu2e, hk₄def]
        calc _ = (u 2 * exp (-(c₂ * a)) + d₄) + u 2 * ε₃ + ε₄ := by ring
          _ = k := by rw [h3, h4, hε₄def]; ring
      rw [hsplit, ← htot]
      exact abs_add_le_of_bounds h2 (exp_pos _) P3.le hd₄.le hε₄.le P4 hy3 hm hu2pos.le

end Domains.Biology.Ecology.LPAATribolium
