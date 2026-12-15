/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.AsyncIteration

public import CSLibExt.MachineLearning.StochasticApproximation.NoiseAveraging

/-!
# Scaled iterates

Tsitsiklis (1994), proof of Theorem 1 (pp. 190-192), with general positive weights `v`: the
running weighted maximum `M(t)` (eq. (12)), the box radius `G(t)` with eqs. (13) and (14), the
rescaled noise `w_i(t) / (v_i G(t))`, Lemma 2 with eq. (15) (`ae_uniform_tail_scaledNoise`) and
Lemma 3 (`box_invariant`). Lemma 3 is stated without the source's premise that `x` is unbounded,
which its proof does not use, and carries the running-maximum invariant. `ae_scaledIterate`
isolates the scaled-iterate argument of the proof of Theorem 1.

The noise hypotheses use `IsCenteredNoise` with the envelope `A + B * M₁(t) ^ 2`, where `M₁` is
the unit-weight running maximum (Assumption 2(e)); the iteration map is assumed Borel measurable,
which gives the measurability of `M` and `G` that the source calls easily seen.

`ae_uniform_tail_scaledNoise_of_stronglyAdapted` and `ae_scaledIterate_of_stronglyAdapted` assume
instead that the iterates are adapted, which is all that this measurability needs: they need no
Borel map, measurable initial state or measurable read times, and the first needs no update rule.
`ae_uniform_tail_scaledNoise` and `ae_scaledIterate` follow from them through
`IsAsyncIteration.stronglyAdapted`. `weightedMaxNorm_eq_norm_div` and `runMax_one_eq_norm` write
the weighted maximum norm and the unit-weight running maximum as maximum norms.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16
  (1994), 185-202.
-/

@[expose] public section

open MeasureTheory Filter Topology

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging

namespace Cslib.MachineLearning.StochasticApproximation.ScaledIterate

variable {Ω ι : Type*}

/-- Running weighted maximum `M(t) = max_{s ≤ t} ‖x(s)‖_v` of one path (eq. (12)). -/
noncomputable def runMax (v : ι → ℝ) (x : ℕ → ι → ℝ) : ℕ → ℝ
  | 0 => weightedMaxNorm v (x 0)
  | t + 1 => max (runMax v x t) (weightedMaxNorm v (x (t + 1)))

/-- Box radius (p. 191): `G(0) = max (M 0) G₀`; unchanged while `M(t+1) ≤ (1+ε) G(t)`,
otherwise reset by the `sInf` grid rule below. For `G₀ > 0` and `ε > 0`, that reset is the
least grid point `G₀ (1+ε)^k` at least `M(t+1)`. -/
noncomputable def boxRadius (G₀ ε : ℝ) (M : ℕ → ℝ) : ℕ → ℝ
  | 0 => max (M 0) G₀
  | t + 1 =>
    if M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t then boxRadius G₀ ε M t
    else G₀ * (1 + ε) ^ sInf {k : ℕ | M (t + 1) ≤ G₀ * (1 + ε) ^ k}

/-- The box radius along the path `ω`. -/
noncomputable def boxProcess (v : ι → ℝ) (G₀ ε : ℝ) (x : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  boxRadius G₀ ε (runMax v fun s => x s ω) t

/-- Rescaled noise `w_i(t) / (v_i G(t))` (p. 191, weighted). -/
noncomputable def scaledNoise (v : ι → ℝ) (G : ℕ → Ω → ℝ) (w : ι → ℕ → Ω → ℝ) (i : ι) (t : ℕ)
    (ω : Ω) : ℝ :=
  w i t ω / (v i * G t ω)

section Box

variable {G₀ ε : ℝ}

theorem boxRadius_zero (G₀ ε : ℝ) (M : ℕ → ℝ) : boxRadius G₀ ε M 0 = max (M 0) G₀ := by
  rfl

theorem boxRadius_succ (G₀ ε : ℝ) (M : ℕ → ℝ) (t : ℕ) :
    boxRadius G₀ ε M (t + 1) =
      if M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t then boxRadius G₀ ε M t
      else G₀ * (1 + ε) ^ sInf {k : ℕ | M (t + 1) ≤ G₀ * (1 + ε) ^ k} := by
  rfl

theorem exists_le_mul_pow (hG₀ : 0 < G₀) (hε : 0 < ε) (r : ℝ) :
    ∃ k : ℕ, r ≤ G₀ * (1 + ε) ^ k := by
  have h1 : (1 : ℝ) < 1 + ε := by linarith
  obtain ⟨k, hk⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually
      (eventually_ge_atTop (r / G₀))).exists
  refine ⟨k, ?_⟩
  have h2 := (div_le_iff₀ hG₀).mp hk
  linarith

theorem le_mul_pow_sInf (hG₀ : 0 < G₀) (hε : 0 < ε) (r : ℝ) :
    r ≤ G₀ * (1 + ε) ^ sInf {k : ℕ | r ≤ G₀ * (1 + ε) ^ k} := by
  exact Nat.sInf_mem (s := {k : ℕ | r ≤ G₀ * (1 + ε) ^ k})
    (exists_le_mul_pow hG₀ hε r)

theorem le_boxRadius (hG₀ : 0 < G₀) (hε : 0 < ε) (M : ℕ → ℝ) :
    ∀ t, G₀ ≤ boxRadius G₀ ε M t := by
  intro t
  induction t with
  | zero =>
    rw [boxRadius_zero]
    exact le_max_right _ _
  | succ t ih =>
    rw [boxRadius_succ]
    by_cases h : M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t
    · rw [ite_eq_left h]
      exact ih
    · rw [ite_eq_right h]
      have h1 : (1 : ℝ) ≤ 1 + ε := by linarith
      exact le_mul_of_one_le_right hG₀.le (one_le_pow₀ h1)

theorem boxRadius_pos (hG₀ : 0 < G₀) (hε : 0 < ε) (M : ℕ → ℝ) (t : ℕ) :
    0 < boxRadius G₀ ε M t := by
  exact lt_of_lt_of_le hG₀ (le_boxRadius hG₀ hε M t)

theorem boxRadius_succ_of_le {M : ℕ → ℝ} {t : ℕ}
    (h : M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t) :
    boxRadius G₀ ε M (t + 1) = boxRadius G₀ ε M t := by
  rw [boxRadius_succ, ite_eq_left h]

theorem lt_boxRadius_succ_of_lt (hG₀ : 0 < G₀) (hε : 0 < ε) {M : ℕ → ℝ} {t : ℕ}
    (h : (1 + ε) * boxRadius G₀ ε M t < M (t + 1)) :
    M (t + 1) ≤ boxRadius G₀ ε M (t + 1) ∧ boxRadius G₀ ε M t < boxRadius G₀ ε M (t + 1) := by
  have hnot : ¬ M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t := not_le_of_gt h
  rw [boxRadius_succ, ite_eq_right hnot]
  refine ⟨le_mul_pow_sInf hG₀ hε _, ?_⟩
  have hpos := boxRadius_pos hG₀ hε M t
  have hlt : boxRadius G₀ ε M t < (1 + ε) * boxRadius G₀ ε M t :=
    lt_mul_of_one_lt_left hpos (by linarith)
  exact lt_of_lt_of_le (lt_trans hlt h) (le_mul_pow_sInf hG₀ hε _)

theorem monotone_boxRadius (hG₀ : 0 < G₀) (hε : 0 < ε) (M : ℕ → ℝ) :
    Monotone (boxRadius G₀ ε M) := by
  apply monotone_nat_of_le_succ
  intro t
  by_cases h : M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t
  · rw [boxRadius_succ_of_le h]
  · exact le_of_lt (lt_boxRadius_succ_of_lt hG₀ hε (lt_of_not_ge h)).2

/-- Eq. (13). -/
theorem le_one_add_mul_boxRadius (hG₀ : 0 < G₀) (hε : 0 < ε) (M : ℕ → ℝ) :
    ∀ t, M t ≤ (1 + ε) * boxRadius G₀ ε M t := by
  intro t
  induction t with
  | zero =>
    rw [boxRadius_zero]
    have h1 : (1 : ℝ) ≤ 1 + ε := by linarith
    have hM : M 0 ≤ max (M 0) G₀ := le_max_left _ _
    have hnn : (0 : ℝ) ≤ max (M 0) G₀ := le_trans hG₀.le (le_max_right _ _)
    exact le_trans hM (le_mul_of_one_le_left hnn h1)
  | succ t _ih =>
    by_cases h : M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t
    · rw [boxRadius_succ_of_le h]
      exact h
    · have hle := (lt_boxRadius_succ_of_lt hG₀ hε (lt_of_not_ge h)).1
      have h1 : (1 : ℝ) ≤ 1 + ε := by linarith
      have hpos := (boxRadius_pos hG₀ hε M (t + 1)).le
      exact le_trans hle (le_mul_of_one_le_left hpos h1)

/-- Eq. (14). -/
theorem le_boxRadius_of_lt (hG₀ : 0 < G₀) (hε : 0 < ε) {M : ℕ → ℝ} {t : ℕ}
    (h : boxRadius G₀ ε M t < boxRadius G₀ ε M (t + 1)) :
    M (t + 1) ≤ boxRadius G₀ ε M (t + 1) := by
  have hnot : ¬ M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t := by
    intro hle
    rw [boxRadius_succ_of_le hle] at h
    exact lt_irrefl _ h
  exact (lt_boxRadius_succ_of_lt hG₀ hε (lt_of_not_ge hnot)).1

theorem le_boxRadius_zero (G₀ ε : ℝ) (M : ℕ → ℝ) : M 0 ≤ boxRadius G₀ ε M 0 := by
  rw [boxRadius_zero]
  exact le_max_left _ _

/-- For `G₀ > 0` and `ε > 0`, if `M` is unbounded above, the box radius grows infinitely
often. -/
theorem frequently_boxRadius_lt_succ (hG₀ : 0 < G₀) (hε : 0 < ε) {M : ℕ → ℝ}
    (hM : ¬ BddAbove (Set.range M)) :
    ∃ᶠ t in atTop, boxRadius G₀ ε M t < boxRadius G₀ ε M (t + 1) := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  rw [Filter.eventually_atTop] at hcon
  obtain ⟨T, hT⟩ := hcon
  have hmono := monotone_boxRadius hG₀ hε M
  have hle : ∀ t, T ≤ t → boxRadius G₀ ε M t ≤ boxRadius G₀ ε M T := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ n hnm ih =>
      have h1 : boxRadius G₀ ε M (n + 1) ≤ boxRadius G₀ ε M n :=
        not_lt.mp (hT n hnm)
      exact le_trans h1 ih
  apply hM
  refine ⟨(1 + ε) * boxRadius G₀ ε M T, ?_⟩
  intro y hy
  obtain ⟨t, rfl⟩ := hy
  have hMt := le_one_add_mul_boxRadius hG₀ hε M t
  have hBt : boxRadius G₀ ε M t ≤ boxRadius G₀ ε M T := by
    rcases le_total t T with h | h
    · exact hmono h
    · exact hle t h
  have hpos : (0 : ℝ) ≤ 1 + ε := by linarith
  exact le_trans hMt (mul_le_mul_of_nonneg_left hBt hpos)

end Box

section RunMax

theorem runMax_zero (v : ι → ℝ) (x : ℕ → ι → ℝ) : runMax v x 0 = weightedMaxNorm v (x 0) := by
  rfl

theorem runMax_succ (v : ι → ℝ) (x : ℕ → ι → ℝ) (t : ℕ) :
    runMax v x (t + 1) = max (runMax v x t) (weightedMaxNorm v (x (t + 1))) := by
  rfl

theorem weightedMaxNorm_le_runMax (v : ι → ℝ) (x : ℕ → ι → ℝ) {s t : ℕ} (hst : s ≤ t) :
    weightedMaxNorm v (x s) ≤ runMax v x t := by
  revert hst
  induction t with
  | zero =>
    intro hst
    have hs : s = 0 := by omega
    rw [hs, runMax_zero]
  | succ t ih =>
    intro hst
    rw [runMax_succ]
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_max_right _ _
    · exact le_trans (ih (Nat.le_of_lt_add_one hlt)) (le_max_left _ _)

theorem runMax_le (v : ι → ℝ) (x : ℕ → ι → ℝ) {t : ℕ} {r : ℝ}
    (h : ∀ s ≤ t, weightedMaxNorm v (x s) ≤ r) : runMax v x t ≤ r := by
  revert h
  induction t with
  | zero =>
    intro h
    rw [runMax_zero]
    exact h 0 le_rfl
  | succ t ih =>
    intro h
    rw [runMax_succ]
    have h1 := ih (fun s hs => h s (le_trans hs (Nat.le_succ t)))
    have h2 := h (t + 1) le_rfl
    exact max_le h1 h2

/-- **The weighted maximum norm as a maximum norm.** For finitely many coordinates and positive
weights $v_i$, the weighted maximum norm $\max_i |y_i| / v_i$ of a real vector $y$ equals the
maximum norm $\max_i |y_i / v_i|$ of the rescaled vector $(y_i / v_i)_i$; with no coordinates both
are $0$. The source reduces positive weights to unit weights by rescaling the coordinates; this
identity is that reduction for the norm.

Source: [J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*
(eq. (6), p. 189, and Section 4, p. 190)][tsitsiklis1994asynchronous]. -/
theorem weightedMaxNorm_eq_norm_div [Fintype ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) (y : ι → ℝ) :
    weightedMaxNorm v y = ‖fun i => y i / v i‖ := by
  rw [← weightedMaxNorm_one_eq_norm]
  refine iSup_congr fun i => ?_
  rw [abs_div, abs_of_pos (hv i), div_one]

/-- **The unit-weight running maximum as a maximum norm.** For finitely many coordinates, real
vectors $y(0), y(1), \dots$ and a time $t$, the running maximum with unit weights,
$\max_{s \le t} \max_i |y_i(s)|$, equals the maximum norm of the family $(y(s))_{s \le t}$, the
largest $|y_i(s)|$ over all times $s \le t$ and all coordinates $i$; with no coordinates both are
$0$. -/
theorem runMax_one_eq_norm [Fintype ι] (y : ℕ → ι → ℝ) (t : ℕ) :
    runMax (fun _ => 1) y t = ‖fun s : Fin (t + 1) => y s‖ := by
  refine le_antisymm (runMax_le _ _ fun s hs => ?_) ?_
  · rw [weightedMaxNorm_one_eq_norm]
    exact norm_le_pi_norm (fun s : Fin (t + 1) => y s) ⟨s, Nat.lt_succ_of_le hs⟩
  · have h0 : 0 ≤ runMax (fun _ => 1) y t :=
      (weightedMaxNorm_nonneg (fun _ => one_pos) _).trans
        (weightedMaxNorm_le_runMax _ _ (Nat.zero_le t))
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun s => ?_
    rw [← weightedMaxNorm_one_eq_norm]
    exact weightedMaxNorm_le_runMax _ _ s.is_le

end RunMax

/-- For finitely many coordinates, positive weights `v`, `G₀ > 0` and `ε > 0`: eq. (11) from
Assumption 6 (eq. (9)): on the box of radius `(1 + ε) g` with `g ≥ G₀`, under
the admissibility condition `(1 + ε) (β G₀ + D) ≤ G₀`, each `|F_i|` is at most `v_i g`. `D ≥ 0`
follows from (9) at `0`. -/
theorem abs_apply_le_of_growth [Finite ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {F : (ι → ℝ) → ι → ℝ} {β D G₀ ε g : ℝ} (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + D)
    (hG₀ : 0 < G₀) (hε : 0 < ε) (hpar : (1 + ε) * (β * G₀ + D) ≤ G₀) (hg : G₀ ≤ g)
    {y : ι → ℝ} (hy : weightedMaxNorm v y ≤ (1 + ε) * g) (i : ι) : |F y i| ≤ v i * g := by
  have hw0 : weightedMaxNorm v 0 = 0 := by
    refine le_antisymm ?_ (weightedMaxNorm_nonneg hv 0)
    refine weightedMaxNorm_le hv le_rfl ?_
    intro i
    simp
  have hD : 0 ≤ D := by
    have h0 := hF 0
    rw [hw0] at h0
    have hnn := weightedMaxNorm_nonneg hv (F 0)
    have hle := le_trans hnn h0
    simpa using hle
  have hA : (0 : ℝ) ≤ 1 + ε := by linarith
  have hAD : (0 : ℝ) ≤ (1 + ε) * D := mul_nonneg hA hD
  have e1 : (1 + ε) * (β * G₀ + D) = β * (1 + ε) * G₀ + (1 + ε) * D := by ring
  have hc : β * (1 + ε) * G₀ ≤ 1 * G₀ := by linarith [hpar, e1, hAD]
  have hc1 : β * (1 + ε) ≤ 1 := le_of_mul_le_mul_right hc hG₀
  have hDle : D ≤ (1 - β * (1 + ε)) * g := by
    have h1 : D ≤ (1 + ε) * D := le_mul_of_one_le_left hD (by linarith)
    have h2 : (1 + ε) * D ≤ (1 - β * (1 + ε)) * G₀ := by linarith [hpar, e1]
    have h3 : (1 - β * (1 + ε)) * G₀ ≤ (1 - β * (1 + ε)) * g :=
      mul_le_mul_of_nonneg_left hg (by linarith)
    exact le_trans h1 (le_trans h2 h3)
  have hkey : β * weightedMaxNorm v y + D ≤ g := by
    have h4 : β * weightedMaxNorm v y ≤ β * ((1 + ε) * g) :=
      mul_le_mul_of_nonneg_left hy hβ
    have h5 : β * ((1 + ε) * g) + D ≤ g := by linarith [hDle]
    linarith [h4, h5]
  calc |F y i| ≤ v i * weightedMaxNorm v (F y) := abs_le_mul_weightedMaxNorm hv (F y) i
    _ ≤ v i * (β * weightedMaxNorm v y + D) :=
        mul_le_mul_of_nonneg_left (hF y) (hv i).le
    _ ≤ v i * g := mul_le_mul_of_nonneg_left hkey (hv i).le

/-- Admissible box parameters exist when `0 ≤ β < 1` (p. 191: `γ = 1/(1+ε)`, `βG₀ + D ≤ γG₀`). -/
theorem exists_boxParams {β D : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ G₀ ε : ℝ, 0 < G₀ ∧ 0 < ε ∧ (1 + ε) * (β * G₀ + D) ≤ G₀ := by
  have hβlb : (0 : ℝ) ≤ β := hβ0
  have hε : (0 : ℝ) < (1 - β) / 2 := by linarith [hβlb]
  have hγ : (0 : ℝ) < 1 - (1 + (1 - β) / 2) * β := by
    have e : 1 - (1 + (1 - β) / 2) * β = (1 - β) * (1 - β / 2) := by ring
    rw [e]
    have g1 : (0 : ℝ) < 1 - β := by linarith
    have g2 : (0 : ℝ) < 1 - β / 2 := by linarith
    exact mul_pos g1 g2
  refine ⟨max (((1 + (1 - β) / 2) * D) / (1 - (1 + (1 - β) / 2) * β)) 0 + 1,
    (1 - β) / 2, ?_, hε, ?_⟩
  · have hle : (0 : ℝ) ≤ max (((1 + (1 - β) / 2) * D) / (1 - (1 + (1 - β) / 2) * β)) 0 :=
      le_max_right _ _
    linarith
  · have h1 : ((1 + (1 - β) / 2) * D) / (1 - (1 + (1 - β) / 2) * β) ≤
        max (((1 + (1 - β) / 2) * D) / (1 - (1 + (1 - β) / 2) * β)) 0 + 1 :=
      calc ((1 + (1 - β) / 2) * D) / (1 - (1 + (1 - β) / 2) * β)
          ≤ max (((1 + (1 - β) / 2) * D) / (1 - (1 + (1 - β) / 2) * β)) 0 :=
            le_max_left _ _
        _ ≤ max (((1 + (1 - β) / 2) * D) / (1 - (1 + (1 - β) / 2) * β)) 0 + 1 := by
            linarith
    have h2 := (div_le_iff₀ hγ).mp h1
    linarith

private theorem sa_s3_abs_le {a v_ g R ε : ℝ} (hv_ : 0 < v_)
    (hg : 0 < g) (hR : |R| ≤ ε) (h : |a / v_ - g * R| ≤ g) :
    |a| ≤ v_ * ((1 + ε) * g) := by
  have hve : v_ ≠ 0 := ne_of_gt hv_
  have ha : |a| = |a / v_| * v_ := by
    rw [abs_div, abs_of_pos hv_, div_mul_cancel₀ _ hve]
  have hQR : |g * R| ≤ g * ε := by
    rw [abs_mul, abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left hR hg.le
  have hQ : |a / v_| ≤ g + g * ε := by
    calc |a / v_| = |(a / v_ - g * R) + g * R| := by congr 1; ring
      _ ≤ |a / v_ - g * R| + |g * R| := abs_add_le _ _
      _ ≤ g + g * ε := add_le_add h hQR
  calc |a| = |a / v_| * v_ := ha
    _ ≤ (g + g * ε) * v_ := mul_le_mul_of_nonneg_right hQ hv_.le
    _ = v_ * ((1 + ε) * g) := by ring

/-- **Lemma 3** (p. 192), pathwise and without the source's vacuous "x unbounded" premise: for
the stated asynchronous update with nonfuture reads, the growth bound, positive weights, steps
in `[0, 1]`, `G₀ > 0`, `ε > 0` and the admissibility condition `(1 + ε) (β G₀ + D) ≤ G₀`, from a
time `t₀` with
`M(t₀) ≤ G(t₀)` after which every rescaled restarted noise stays within `ε`, the rescaled
iterate stays within `1` of the rescaled noise and the box radius never changes. -/
theorem box_invariant [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ}
    {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} {v : ι → ℝ} {β D G₀ ε : ℝ}
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + D)
    (hG₀ : 0 < G₀) (hε : 0 < ε) (hpar : (1 + ε) * (β * G₀ + D) ≤ G₀)
    {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1) {t₀ : ℕ}
    (hM : runMax v (fun s => x s ω) t₀ ≤ boxProcess v G₀ ε x t₀ ω)
    (hW : ∀ i n, |restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω| ≤ ε)
    (n : ℕ) :
    boxProcess v G₀ ε x (t₀ + n) ω = boxProcess v G₀ ε x t₀ ω ∧
      ∀ i, |x (t₀ + n) ω i / v i - boxProcess v G₀ ε x t₀ ω *
          restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω|
        ≤ boxProcess v G₀ ε x t₀ ω := by
  have hg0 : 0 < boxProcess v G₀ ε x t₀ ω := boxRadius_pos hG₀ hε _ _
  have hGg : G₀ ≤ boxProcess v G₀ ε x t₀ ω := le_boxRadius hG₀ hε _ _
  induction n with
  | zero =>
    rw [Nat.add_zero]
    refine ⟨rfl, ?_⟩
    intro i
    have hW0 : restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ 0 ω = 0 :=
      rfl
    rw [hW0, mul_zero, sub_zero, abs_div, abs_of_pos (hv i)]
    exact le_trans (div_le_weightedMaxNorm v (x t₀ ω) i)
      (le_trans (weightedMaxNorm_le_runMax v (fun s => x s ω) le_rfl) hM)
  | succ n ih =>
    obtain ⟨hBn, hcoord⟩ := ih
    have hMeq : t₀ + (n + 1) = t₀ + n + 1 := by omega
    have hRM : runMax v (fun s => x s ω) (t₀ + n) ≤
        (1 + ε) * boxProcess v G₀ ε x t₀ ω := by
      have h := le_one_add_mul_boxRadius hG₀ hε (runMax v fun s => x s ω) (t₀ + n)
      have hBeq : boxRadius G₀ ε (runMax v fun s => x s ω) (t₀ + n) =
          boxProcess v G₀ ε x t₀ ω := hBn
      rw [hBeq] at h
      exact h
    have hwMax_delay : ∀ j s, s ≤ t₀ + n →
        |x s ω j| ≤ v j * ((1 + ε) * boxProcess v G₀ ε x t₀ ω) := by
      intro j s hs
      calc |x s ω j| ≤ v j * weightedMaxNorm v (x s ω) :=
            abs_le_mul_weightedMaxNorm hv (x s ω) j
        _ ≤ v j * ((1 + ε) * boxProcess v G₀ ε x t₀ ω) :=
            mul_le_mul_of_nonneg_left
              (le_trans (weightedMaxNorm_le_runMax v (fun s => x s ω) hs) hRM)
              (hv j).le
    have hyB : ∀ i, weightedMaxNorm v (delayedState x τ i (t₀ + n) ω) ≤
        (1 + ε) * boxProcess v G₀ ε x t₀ ω := by
      intro i
      refine weightedMaxNorm_le hv ?hr ?h
      · exact mul_nonneg (by linarith) hg0.le
      · intro j
        exact hwMax_delay j (τ i j (t₀ + n) ω) (hτ_le i j (t₀ + n) ω)
    have hFbound : ∀ i, |F (delayedState x τ i (t₀ + n) ω) i| ≤
        v i * boxProcess v G₀ ε x t₀ ω := by
      intro i
      exact abs_apply_le_of_growth hv hβ hF hG₀ hε hpar hGg (hyB i) i
    have hstep : ∀ i, |x (t₀ + (n + 1)) ω i / v i -
        boxProcess v G₀ ε x t₀ ω *
          restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ (n + 1) ω| ≤
        boxProcess v G₀ ε x t₀ ω := by
      intro i
      obtain ⟨hα0, hα1⟩ := Set.mem_Icc.mp (hα i (t₀ + n))
      have hxU := hx (t₀ + n) ω i
      have hR : restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ (n + 1) ω =
          (1 - α i (t₀ + n) ω) *
              restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω +
            α i (t₀ + n) ω * scaledNoise v (boxProcess v G₀ ε x) w i (t₀ + n) ω :=
        rfl
      have hS : scaledNoise v (boxProcess v G₀ ε x) w i (t₀ + n) ω =
          w i (t₀ + n) ω / (v i * boxProcess v G₀ ε x (t₀ + n) ω) := rfl
      rw [hMeq, hxU, hR, hS, hBn]
      have hvi : v i ≠ 0 := ne_of_gt (hv i)
      have hg0' : boxProcess v G₀ ε x t₀ ω ≠ 0 := ne_of_gt hg0
      have hvg : v i * boxProcess v G₀ ε x t₀ ω ≠ 0 := mul_ne_zero hvi hg0'
      have he := hcoord i
      have hFv := hFbound i
      have e3 : |F (delayedState x τ i (t₀ + n) ω) i / v i| ≤
          boxProcess v G₀ ε x t₀ ω := by
        rw [abs_div, abs_of_pos (hv i), div_le_iff₀ (hv i)]
        linarith [hFv]
      have hfin : |(1 - α i (t₀ + n) ω) *
            (x (t₀ + n) ω i / v i - boxProcess v G₀ ε x t₀ ω *
              restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω) +
            α i (t₀ + n) ω * (F (delayedState x τ i (t₀ + n) ω) i / v i)| ≤
          boxProcess v G₀ ε x t₀ ω := by
        have e1 : |1 - α i (t₀ + n) ω| = 1 - α i (t₀ + n) ω :=
          abs_of_nonneg (by linarith)
        have e2 : |α i (t₀ + n) ω| = α i (t₀ + n) ω := abs_of_nonneg hα0
        calc |(1 - α i (t₀ + n) ω) *
                (x (t₀ + n) ω i / v i - boxProcess v G₀ ε x t₀ ω *
                  restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω) +
                α i (t₀ + n) ω * (F (delayedState x τ i (t₀ + n) ω) i / v i)|
              ≤ |(1 - α i (t₀ + n) ω) *
                (x (t₀ + n) ω i / v i - boxProcess v G₀ ε x t₀ ω *
                  restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω)| +
                |α i (t₀ + n) ω * (F (delayedState x τ i (t₀ + n) ω) i / v i)| :=
              abs_add_le _ _
          _ = |1 - α i (t₀ + n) ω| *
                |x (t₀ + n) ω i / v i - boxProcess v G₀ ε x t₀ ω *
                  restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω| +
                |α i (t₀ + n) ω| * |F (delayedState x τ i (t₀ + n) ω) i / v i| := by
              rw [abs_mul, abs_mul]
          _ = (1 - α i (t₀ + n) ω) *
                |x (t₀ + n) ω i / v i - boxProcess v G₀ ε x t₀ ω *
                  restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω| +
                α i (t₀ + n) ω * |F (delayedState x τ i (t₀ + n) ω) i / v i| := by
              rw [e1, e2]
          _ ≤ (1 - α i (t₀ + n) ω) * boxProcess v G₀ ε x t₀ ω +
                α i (t₀ + n) ω * boxProcess v G₀ ε x t₀ ω := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_left he (by linarith)
              · exact mul_le_mul_of_nonneg_left e3 hα0
          _ = boxProcess v G₀ ε x t₀ ω := by ring
      have hid : (x (t₀ + n) ω i + α i (t₀ + n) ω *
            (F (delayedState x τ i (t₀ + n) ω) i - x (t₀ + n) ω i +
              w i (t₀ + n) ω)) / v i -
            boxProcess v G₀ ε x t₀ ω *
              ((1 - α i (t₀ + n) ω) *
                  restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω +
                α i (t₀ + n) ω *
                  (w i (t₀ + n) ω / (v i * boxProcess v G₀ ε x t₀ ω))) =
            (1 - α i (t₀ + n) ω) *
              (x (t₀ + n) ω i / v i - boxProcess v G₀ ε x t₀ ω *
                restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω) +
              α i (t₀ + n) ω * (F (delayedState x τ i (t₀ + n) ω) i / v i) := by
        field_simp
        ring
      rw [hid]
      exact hfin
    have hle : runMax v (fun s => x s ω) (t₀ + n + 1) ≤
        (1 + ε) * boxRadius G₀ ε (runMax v fun s => x s ω) (t₀ + n) := by
      have hBeq : boxRadius G₀ ε (runMax v fun s => x s ω) (t₀ + n) =
          boxProcess v G₀ ε x t₀ ω := hBn
      rw [hBeq]
      refine runMax_le v (fun s => x s ω) ?_
      intro s hs
      by_cases hsn : s ≤ t₀ + n
      · exact le_trans (weightedMaxNorm_le_runMax v (fun s => x s ω) hsn) hRM
      · have hseq : s = t₀ + n + 1 := by omega
        rw [hseq]
        have hr : 0 ≤ (1 + ε) * boxProcess v G₀ ε x t₀ ω :=
          mul_nonneg (by linarith) hg0.le
        exact weightedMaxNorm_le hv hr (fun j =>
          sa_s3_abs_le (hv j) hg0 (hW j (n + 1)) (hstep j))
    have hbox1 : boxProcess v G₀ ε x (t₀ + (n + 1)) ω =
        boxProcess v G₀ ε x (t₀ + n) ω := by
      rw [hMeq]
      exact boxRadius_succ_of_le (M := runMax v fun s => x s ω) (t := t₀ + n) hle
    exact ⟨hbox1.trans hBn, hstep⟩

/-- The triangle-inequality step used with Lemma 3: at one coordinate and time, for a positive
weight `vᵢ`, if `|R| ≤ ε`
and `|xᵢ / vᵢ - g R| ≤ g`, then `|xᵢ| ≤ vᵢ (1 + ε) g`. The all-later-times application is in the
main theorem below. -/
theorem abs_le_of_box_invariant [Finite ι] {x : ℕ → Ω → ι → ℝ} {v : ι → ℝ} {g R ε : ℝ}
    (hv : ∀ i, 0 < v i) (hg : 0 < g) {ω : Ω} {t i} (hR : |R| ≤ ε)
    (h : |x t ω i / v i - g * R| ≤ g) : |x t ω i| ≤ v i * ((1 + ε) * g) := by
  exact sa_s3_abs_le (hv i) hg hR h

section Measurability

variable {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}

theorem measurable_weightedMaxNorm [Finite ι] (v : ι → ℝ) :
    Measurable (weightedMaxNorm v : (ι → ℝ) → ℝ) := by
  unfold weightedMaxNorm
  have h2 : ∀ i, Measurable (fun x : ι → ℝ => |x i|) := fun i =>
    continuous_abs.measurable.comp (measurable_pi_apply i)
  have h : ∀ i, Measurable (fun x : ι → ℝ => |x i| / v i) := fun i =>
    Measurable.div_const (h2 i) (v i)
  exact Measurable.iSup h

theorem stronglyAdapted_runMax [Finite ι] {x : ℕ → Ω → ι → ℝ} (hx : StronglyAdapted ℱ x)
    (v : ι → ℝ) : StronglyAdapted ℱ fun t ω => runMax v (fun s => x s ω) t := by
  have hW : ∀ t, Measurable[ℱ t] (fun ω => weightedMaxNorm v (x t ω)) := fun t =>
    Measurable.comp (g := weightedMaxNorm v) (f := x t)
      (measurable_weightedMaxNorm v) (hx t).measurable
  intro t
  induction t with
  | zero =>
    simp only [runMax_zero]
    exact (hW 0).stronglyMeasurable
  | succ t ih =>
    simp only [runMax_succ]
    have hA : Measurable[ℱ (t + 1)] (fun ω => runMax v (fun s => x s ω) t) :=
      (ih.mono (Filtration.mono ℱ (Nat.le_succ t))).measurable
    exact ((hA.max (hW (t + 1)))).stronglyMeasurable

theorem measurable_sInf_le_mul_pow {G₀ ε : ℝ} (hG₀ : 0 < G₀) (hε : 0 < ε) :
    Measurable fun r : ℝ => sInf {k : ℕ | r ≤ G₀ * (1 + ε) ^ k} := by
  apply Monotone.measurable
  intro r₁ r₂ h
  apply Nat.sInf_le
  have hne : {k : ℕ | r₂ ≤ G₀ * (1 + ε) ^ k}.Nonempty := exists_le_mul_pow hG₀ hε r₂
  have hmem := Nat.sInf_mem hne
  exact le_trans h hmem

theorem stronglyAdapted_boxProcess [Finite ι] {x : ℕ → Ω → ι → ℝ} (hx : StronglyAdapted ℱ x)
    (v : ι → ℝ) {G₀ ε : ℝ} (hG₀ : 0 < G₀) (hε : 0 < ε) :
    StronglyAdapted ℱ (boxProcess v G₀ ε x) := by
  have hR : StronglyAdapted ℱ fun t ω => runMax v (fun s => x s ω) t :=
    stronglyAdapted_runMax hx v
  intro t
  induction t with
  | zero =>
    unfold boxProcess
    simp only [boxRadius_zero]
    have hA : Measurable[ℱ 0] (fun ω => runMax v (fun s => x s ω) 0) := (hR 0).measurable
    exact (hA.max measurable_const).stronglyMeasurable
  | succ t ih =>
    unfold boxProcess
    simp only [boxRadius_succ]
    apply Measurable.stronglyMeasurable
    refine Measurable.ite ?_ ?_ ?_
    · have hM : Measurable[ℱ (t + 1)] (fun ω => runMax v (fun s => x s ω) (t + 1)) :=
        (hR (t + 1)).measurable
      have hB : Measurable[ℱ (t + 1)]
          (fun ω => (1 + ε) * boxRadius G₀ ε (runMax v fun s => x s ω) t) :=
        ((ih.mono (Filtration.mono ℱ (Nat.le_succ t))).measurable.const_mul (1 + ε))
      exact measurableSet_le hM hB
    · exact (ih.mono (Filtration.mono ℱ (Nat.le_succ t))).measurable
    · have hpow : Measurable (fun n : ℕ => G₀ * (1 + ε) ^ n) := Measurable.of_discrete
      have hsInf : Measurable[ℱ (t + 1)]
          (fun ω => sInf {k : ℕ | runMax v (fun s => x s ω) (t + 1) ≤ G₀ * (1 + ε) ^ k}) :=
        Measurable.comp (g := fun r : ℝ => sInf {k : ℕ | r ≤ G₀ * (1 + ε) ^ k})
          (f := fun ω => runMax v (fun s => x s ω) (t + 1))
          (measurable_sInf_le_mul_pow hG₀ hε) (hR (t + 1)).measurable
      exact hpow.comp hsInf

end Measurability

/-- Rescaled noise bridge: `IsCenteredNoise.div` with the predictable scale `v_i G(t)`. -/
theorem isCenteredNoise_scaledNoise [Finite ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m0} {x : ℕ → Ω → ι → ℝ} {w : ι → ℕ → Ω → ℝ} {v : ι → ℝ}
    {A B G₀ ε : ℝ} (hx_adapted : StronglyAdapted ℱ x)
    (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hv : ∀ i, 0 < v i) (hG₀ : 0 < G₀) (hε : 0 < ε) (i : ι) (t : ℕ) :
    IsCenteredNoise (ℱ t) μ (scaledNoise v (boxProcess v G₀ ε x) w i t) fun ω =>
      (A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) /
        (v i * boxProcess v G₀ ε x t ω) ^ 2 := by
  have hG : StronglyAdapted ℱ (boxProcess v G₀ ε x) :=
    stronglyAdapted_boxProcess hx_adapted v hG₀ hε
  have hwm : Measurable[m0] (w i t) :=
    ((hw_meas i t).mono (Filtration.le ℱ (t + 1))).measurable
  have hGm : StronglyMeasurable[ℱ t] (fun ω => v i * boxProcess v G₀ ε x t ω) :=
    (hG t).const_mul (v i)
  have hG₀' : 0 < v i * G₀ := mul_pos (hv i) hG₀
  have hle : ∀ᵐ ω ∂μ, v i * G₀ ≤ v i * boxProcess v G₀ ε x t ω :=
    Filter.Eventually.of_forall fun ω =>
      mul_le_mul_of_nonneg_left (le_boxRadius hG₀ hε (runMax v fun s => x s ω) t)
        (le_of_lt (hv i))
  unfold scaledNoise
  exact IsCenteredNoise.div hwm hGm hG₀' hle (hw i t)

/-- For finitely many coordinates, positive weights, `G₀ > 0` and `ε > 0`, for each path and
coordinate the rescaled envelope is bounded above over time. -/
theorem bddAbove_scaledEnvelope [Finite ι] {x : ℕ → Ω → ι → ℝ} {v : ι → ℝ} {A B G₀ ε : ℝ}
    (hv : ∀ i, 0 < v i) (hG₀ : 0 < G₀) (hε : 0 < ε) (ω : Ω) (i : ι) :
    BddAbove (Set.range fun t => (A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) /
      (v i * boxProcess v G₀ ε x t ω) ^ 2) := by
  have hV : BddAbove (Set.range v) := Finite.bddAbove_range v
  have hvV : ∀ j, v j ≤ ⨆ j, v j := fun j => le_ciSup hV j
  have hV0 : 0 ≤ ⨆ j, v j := le_trans (le_of_lt (hv i)) (hvV i)
  have hM0 : ∀ t, 0 ≤ runMax v (fun s => x s ω) t := fun t =>
    le_trans (weightedMaxNorm_nonneg hv _) (weightedMaxNorm_le_runMax v _ (Nat.zero_le t))
  have hR0 : ∀ t, 0 ≤ runMax (fun _ => 1) (fun s => x s ω) t := fun t =>
    le_trans (weightedMaxNorm_nonneg (fun _ => one_pos) _)
      (weightedMaxNorm_le_runMax _ _ (Nat.zero_le t))
  have hRM : ∀ t, runMax (fun _ => 1) (fun s => x s ω) t ≤
      (⨆ j, v j) * runMax v (fun s => x s ω) t := by
    intro t
    apply runMax_le
    intro s hs
    refine weightedMaxNorm_le (fun j => one_pos) (mul_nonneg hV0 (hM0 t)) ?_
    intro j
    calc |x s ω j| ≤ v j * weightedMaxNorm v (x s ω) := abs_le_mul_weightedMaxNorm hv _ j
      _ ≤ v j * runMax v (fun s => x s ω) t :=
        mul_le_mul_of_nonneg_left (weightedMaxNorm_le_runMax v (fun s => x s ω) hs)
          (le_of_lt (hv j))
      _ ≤ (⨆ k, v k) * runMax v (fun s => x s ω) t :=
        mul_le_mul_of_nonneg_right (hvV j) (hM0 t)
      _ = 1 * ((⨆ k, v k) * runMax v (fun s => x s ω) t) := (one_mul _).symm
  have hMG : ∀ t, runMax v (fun s => x s ω) t ≤ (1 + ε) * boxProcess v G₀ ε x t ω :=
    fun t => le_one_add_mul_boxRadius hG₀ hε (runMax v fun s => x s ω) t
  have hG : ∀ t, G₀ ≤ boxProcess v G₀ ε x t ω :=
    fun t => le_boxRadius hG₀ hε (runMax v fun s => x s ω) t
  have hGpos : ∀ t, 0 < boxProcess v G₀ ε x t ω := fun t => lt_of_lt_of_le hG₀ (hG t)
  have hRle : ∀ t, runMax (fun _ => 1) (fun s => x s ω) t ≤
      (⨆ j, v j) * (1 + ε) * boxProcess v G₀ ε x t ω := by
    intro t
    calc runMax (fun _ => 1) (fun s => x s ω) t
        ≤ (⨆ j, v j) * runMax v (fun s => x s ω) t := hRM t
      _ ≤ (⨆ j, v j) * ((1 + ε) * boxProcess v G₀ ε x t ω) :=
        mul_le_mul_of_nonneg_left (hMG t) hV0
      _ = (⨆ j, v j) * (1 + ε) * boxProcess v G₀ ε x t ω := (mul_assoc _ _ _).symm
  have hDpos : ∀ t, 0 < (v i * boxProcess v G₀ ε x t ω) ^ 2 :=
    fun t => pow_pos (mul_pos (hv i) (hGpos t)) 2
  have hD₀pos : 0 < (v i * G₀) ^ 2 := pow_pos (mul_pos (hv i) hG₀) 2
  have hDle : ∀ t, (v i * G₀) ^ 2 ≤ (v i * boxProcess v G₀ ε x t ω) ^ 2 := fun t =>
    pow_le_pow_left₀ (mul_nonneg (le_of_lt (hv i)) (le_of_lt hG₀))
      (mul_le_mul_of_nonneg_left (hG t) (le_of_lt (hv i))) 2
  have hA1 : ∀ t, A / (v i * boxProcess v G₀ ε x t ω) ^ 2 ≤
      |A| / (v i * boxProcess v G₀ ε x t ω) ^ 2 := fun t => by
    rw [div_le_div_iff_of_pos_right (hDpos t)]
    exact le_abs_self A
  have hA2 : ∀ t, |A| / (v i * boxProcess v G₀ ε x t ω) ^ 2 ≤ |A| / (v i * G₀) ^ 2 := by
    intro t
    by_cases hA : A = 0
    · simp [hA]
    · rw [div_le_div_iff_of_pos_left (abs_pos.mpr hA) (hDpos t) hD₀pos]
      exact hDle t
  have hq0 : ∀ t, 0 ≤ runMax (fun _ => 1) (fun s => x s ω) t /
      (v i * boxProcess v G₀ ε x t ω) :=
    fun t => div_nonneg (hR0 t) (le_of_lt (mul_pos (hv i) (hGpos t)))
  have hqle : ∀ t, runMax (fun _ => 1) (fun s => x s ω) t / (v i * boxProcess v G₀ ε x t ω) ≤
      (⨆ j, v j) * (1 + ε) / v i := by
    intro t
    have h1 : runMax (fun _ => 1) (fun s => x s ω) t / (v i * boxProcess v G₀ ε x t ω) ≤
        ((⨆ j, v j) * (1 + ε) * boxProcess v G₀ ε x t ω) /
          (v i * boxProcess v G₀ ε x t ω) := by
      rw [div_le_div_iff_of_pos_right (mul_pos (hv i) (hGpos t))]
      exact hRle t
    have h2 : ((⨆ j, v j) * (1 + ε) * boxProcess v G₀ ε x t ω) /
          (v i * boxProcess v G₀ ε x t ω) = (⨆ j, v j) * (1 + ε) / v i :=
      mul_div_mul_right _ _ (ne_of_gt (hGpos t))
    rw [h2] at h1
    exact h1
  have hsq : ∀ t, runMax (fun _ => 1) (fun s => x s ω) t ^ 2 /
      (v i * boxProcess v G₀ ε x t ω) ^ 2 =
      (runMax (fun _ => 1) (fun s => x s ω) t /
        (v i * boxProcess v G₀ ε x t ω)) ^ 2 := fun t => by
    rw [div_pow]
  have hB1 : ∀ t, B * (runMax (fun _ => 1) (fun s => x s ω) t ^ 2 /
      (v i * boxProcess v G₀ ε x t ω) ^ 2) ≤
      |B| * ((⨆ j, v j) * (1 + ε) / v i) ^ 2 := by
    intro t
    calc B * (runMax (fun _ => 1) (fun s => x s ω) t ^ 2 /
            (v i * boxProcess v G₀ ε x t ω) ^ 2)
        = B * (runMax (fun _ => 1) (fun s => x s ω) t /
            (v i * boxProcess v G₀ ε x t ω)) ^ 2 := by
          rw [hsq t]
      _ ≤ |B| * (runMax (fun _ => 1) (fun s => x s ω) t /
            (v i * boxProcess v G₀ ε x t ω)) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
      _ ≤ |B| * ((⨆ j, v j) * (1 + ε) / v i) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hq0 t) (hqle t) 2) (abs_nonneg B)
  have hE : ∀ t, (A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) /
      (v i * boxProcess v G₀ ε x t ω) ^ 2 ≤
      |A| / (v i * G₀) ^ 2 + |B| * ((⨆ j, v j) * (1 + ε) / v i) ^ 2 := by
    intro t
    have hsplit : (A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) /
        (v i * boxProcess v G₀ ε x t ω) ^ 2 =
        A / (v i * boxProcess v G₀ ε x t ω) ^ 2 +
          B * (runMax (fun _ => 1) (fun s => x s ω) t ^ 2 /
            (v i * boxProcess v G₀ ε x t ω) ^ 2) := by
      rw [add_div, mul_div_assoc]
    rw [hsplit]
    exact add_le_add (le_trans (hA1 t) (hA2 t)) (hB1 t)
  refine ⟨|A| / (v i * G₀) ^ 2 + |B| * ((⨆ j, v j) * (1 + ε) / v i) ^ 2, ?_⟩
  intro y hy
  obtain ⟨t, rfl⟩ := hy
  exact hE t

section Main

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
  [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ} {τ : ι → ι → ℕ → Ω → ℕ}
  {x : ℕ → Ω → ι → ℝ} {v : ι → ℝ} {β D A B C G₀ ε : ℝ}

/-- **Uniform tail bound for the rescaled noise of adapted iterates.** Let
$(\mathcal F_t)_{t \in \mathbb N}$ be a filtration on a probability space and let finitely many
coordinates $i$ carry positive weights $v_i$. Let $x(t)$ be random real vectors, adapted (each
$x(t)$ is $\mathcal F_t$-measurable), let the random real steps $\alpha_i(t)$ be adapted, and let
the random real noise terms $w_i(t)$ be $\mathcal F_{t+1}$-measurable. For real constants $A$ and
$B$, suppose that, given $\mathcal F_t$, the positive and negative parts of $w_i(t)$ have equal
conditional expectations and $w_i(t)^2$ has conditional expectation at most
$\max(A + B M_1(t)^2, 0)$, where $M_1(t) = \max_{s \le t} \max_j |x_j(s)|$; these are conditional
expectations of $[0, \infty]$-valued functions, so no integrability is assumed. For a real
constant $C$, suppose that almost surely, for every $i$, $\alpha_i(t) \in [0, 1]$ for every $t$,
$\sum_t \alpha_i(t) = \infty$, and $\sum_{t < n} \alpha_i(t)^2 \le C$ for every $n$.

For $G_0 > 0$ and $\varepsilon > 0$, let $G(t)$ be the box radius of the running weighted maximum
$M(t) = \max_{s \le t} \max_j |x_j(s)| / v_j$: $G(0) = \max(M(0), G_0)$, and $G(t + 1)$ is
$G(t)$ if $M(t + 1) \le (1 + \varepsilon) G(t)$ and otherwise the least
$G_0 (1 + \varepsilon)^k$ with $k \in \mathbb N$ that is at least $M(t + 1)$. For each time
$t_0$, let $\tilde W_i(t; t_0)$, for $t \ge t_0$, be the average of the rescaled noise restarted
at $t_0$: $\tilde W_i(t_0; t_0) = 0$ and
$\tilde W_i(t + 1; t_0) = (1 - \alpha_i(t)) \tilde W_i(t; t_0) + \alpha_i(t) w_i(t) / (v_i G(t))$.
Then almost surely, for every $\delta > 0$, some time $T$ gives $|\tilde W_i(t; t_0)| \le \delta$
for every coordinate $i$ and all times $T \le t_0 \le t$.

This is the source's Lemma 2 in the form that its eq. (15) uses (both p. 192). The source proves
it for the iterates of its asynchronous algorithm under its Assumptions 2 and 3, with unit
weights, to which it reduces positive weights (Section 4, p. 190), with particular $G_0$ and
$\varepsilon$ and with the noise rescaled by $G(t)$ (p. 191), and it states without proof that
$M(t)$ and $G(t)$ are $\mathcal F_t$-measurable (p. 191). Here $x$ is any adapted process, with no
update rule, and the weights, $G_0$ and $\varepsilon$ are arbitrary; these extensions are derived
here.

Source: [J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*
(Section 4, pp. 190–192: eqs. (12)–(15) and Lemma 2)][tsitsiklis1994asynchronous]. -/
theorem ae_uniform_tail_scaledNoise_of_stronglyAdapted (hx_adapted : StronglyAdapted ℱ x)
    (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i))
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hv : ∀ i, 0 < v i) (hG₀ : 0 < G₀) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n,
      |restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω| ≤ δ := by
  have hG : StronglyAdapted ℱ (boxProcess v G₀ ε x) :=
    stronglyAdapted_boxProcess hx_adapted v hG₀ hε
  have hR : StronglyAdapted ℱ (fun t ω => runMax (fun _ => 1) (fun s => x s ω) t) :=
    stronglyAdapted_runMax hx_adapted (fun _ => 1)
  have hB_adapted : ∀ i, StronglyAdapted ℱ (fun t ω =>
      (A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) /
        (v i * boxProcess v G₀ ε x t ω) ^ 2) := by
    intro i t
    exact ((((hR t).pow 2).const_mul B).const_add A).div (((hG t).const_mul (v i)).pow 2)
  have hw_meas' : ∀ i t, StronglyMeasurable[ℱ (t + 1)]
      (scaledNoise v (boxProcess v G₀ ε x) w i t) := by
    intro i t
    change StronglyMeasurable[ℱ (t + 1)]
      (fun ω => w i t ω / (v i * boxProcess v G₀ ε x t ω))
    exact (hw_meas i t).div
      (((hG t).mono (Filtration.mono ℱ (Nat.le_succ t))).const_mul (v i))
  have hw' : ∀ i t, IsCenteredNoise (ℱ t) μ (scaledNoise v (boxProcess v G₀ ε x) w i t)
      (fun ω => (A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) /
        (v i * boxProcess v G₀ ε x t ω) ^ 2) :=
    fun i t => isCenteredNoise_scaledNoise hx_adapted hw_meas hw hv hG₀ hε i t
  have hB_bdd : ∀ᵐ ω ∂μ, ∀ i, BddAbove (Set.range fun t =>
      (A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) /
        (v i * boxProcess v G₀ ε x t ω) ^ 2) :=
    Filter.Eventually.of_forall fun ω i => bddAbove_scaledEnvelope hv hG₀ hε ω i
  have hW : ∀ᵐ ω ∂μ, ∀ i t, restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) 0 (t + 1) ω =
      (1 - α i t ω) * restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) 0 t ω +
        α i t ω * scaledNoise v (boxProcess v G₀ ε x) w i t ω :=
    Filter.Eventually.of_forall fun ω i t => by simp [restart]
  have hmain := ae_tendsto_zero_and_uniform_tail_fintype (w := fun i =>
      scaledNoise v (boxProcess v G₀ ε x) w i)
    (B := fun i t ω => (A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) /
      (v i * boxProcess v G₀ ε x t ω) ^ 2)
    (W := fun i => restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) 0)
    hα_adapted hB_adapted hw_meas' hw' hα01 hα_div hα_sq hB_bdd hW
  filter_upwards [hmain] with ω h using h.2

/-- **Uniform tail bound for restarted averages of the rescaled noise** (Lemma 2 with eq. (15)):
for positive weights, `G₀ > 0` and `ε > 0`, almost surely, for every `δ > 0`, every rescaled
restarted noise stays within `δ` after one common late time. -/
theorem ae_uniform_tail_scaledNoise
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hF_meas : Measurable F)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hv : ∀ i, 0 < v i) (hG₀ : 0 < G₀) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n,
      |restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω| ≤ δ :=
  ae_uniform_tail_scaledNoise_of_stronglyAdapted
    (hx.stronglyAdapted hF_meas hx0 hα_adapted hw_meas hτ_meas hτ_le) hw_meas hα_adapted hw hα01
    hα_div hα_sq hv hG₀ hε

/-- **Scaled-iterate lemma for adapted iterates.** Let $(\mathcal F_t)_{t \in \mathbb N}$ be a
filtration on a probability space, let finitely many coordinates $i$ carry positive weights
$v_i$, and write $\|y\|_v = \max_j |y_j| / v_j$. Let $F$ map real vectors to real vectors, and
let random real iterates $x(t)$, steps $\alpha_i(t)$ and noise terms $w_i(t)$, and read times
$\tau^i_j(t) \le t$ in $\mathbb N$, satisfy on every path
$x_i(t + 1) = x_i(t) + \alpha_i(t) (F_i(x^i(t)) - x_i(t) + w_i(t))$, where
$x^i(t) = (x_j(\tau^i_j(t)))_j$. Suppose that the iterates and the steps are adapted (each $x(t)$
and $\alpha_i(t)$ is $\mathcal F_t$-measurable) and each $w_i(t)$ is $\mathcal F_{t+1}$-measurable;
that, for real constants $A$ and $B$ and given $\mathcal F_t$, the positive and negative parts of
$w_i(t)$ have equal conditional expectations and $w_i(t)^2$ has conditional expectation at most
$\max(A + B M_1(t)^2, 0)$, where $M_1(t) = \max_{s \le t} \max_j |x_j(s)|$ (conditional
expectations of $[0, \infty]$-valued functions, so no integrability is assumed); that, for a real
constant $C$, almost surely, for every $i$, $\alpha_i(t) \in [0, 1]$ for every $t$,
$\sum_t \alpha_i(t) = \infty$, and $\sum_{t < n} \alpha_i(t)^2 \le C$ for every $n$; and that
$\|F(y)\|_v \le \beta \|y\|_v + D$ for every vector $y$, for real constants $\beta \ge 0$ and $D$.

Let $G_0 > 0$ and $\varepsilon > 0$ satisfy $(1 + \varepsilon)(\beta G_0 + D) \le G_0$, and let
$G(t)$ be the box radius of the running weighted maximum $M(t) = \max_{s \le t} \|x(s)\|_v$:
$G(0) = \max(M(0), G_0)$, and $G(t + 1)$ is $G(t)$ if $M(t + 1) \le (1 + \varepsilon) G(t)$ and
otherwise the least $G_0 (1 + \varepsilon)^k$ with $k \in \mathbb N$ that is at least
$M(t + 1)$. Then almost surely some time $T$ has this property: for every $t_0 \ge T$ with
$M(t_0) \le G(t_0)$ and every $t \ge t_0$, $G(t) = G(t_0)$ and
$|x_i(t)| \le v_i (1 + \varepsilon) G(t_0)$ for every coordinate $i$. The statement does not
assert that such a $t_0$ exists.

This is the core of the source's proof of Theorem 1: Lemma 2 with eq. (15) and Lemma 3
(p. 192). The source proves them with unit weights, to which it reduces positive weights
(Section 4, p. 190), for $G_0$ and $\varepsilon$ with $\beta G_0 + D \le \gamma G_0$ and
$\gamma (1 + \varepsilon) = 1$ for some $\gamma \in [0, 1)$, which imply the condition above
(p. 191), and it states Lemma 3 for unbounded iterates, which its proof does not use. It states
without proof that $M(t)$ and $G(t)$ are $\mathcal F_t$-measurable (p. 191); here that comes from
the adapted iterates, so neither $F$ nor the read times need be measurable. The general weights
and parameters and this form of the hypotheses are derived here.

Source: [J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*
(Section 4, pp. 190–192: eqs. (10)–(15) and Lemmas 2 and 3)][tsitsiklis1994asynchronous]. -/
theorem ae_scaledIterate_of_stronglyAdapted
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hx_adapted : StronglyAdapted ℱ x) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i))
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + D)
    (hG₀ : 0 < G₀) (hε : 0 < ε) (hpar : (1 + ε) * (β * G₀ + D) ≤ G₀) :
    ∀ᵐ ω ∂μ, ∃ T, ∀ t₀ ≥ T, runMax v (fun s => x s ω) t₀ ≤ boxProcess v G₀ ε x t₀ ω →
      ∀ n, boxProcess v G₀ ε x (t₀ + n) ω = boxProcess v G₀ ε x t₀ ω ∧
        ∀ i, |x (t₀ + n) ω i| ≤ v i * ((1 + ε) * boxProcess v G₀ ε x t₀ ω) := by
  have htail := ae_uniform_tail_scaledNoise_of_stronglyAdapted hx_adapted hw_meas hα_adapted hw
    hα01 hα_div hα_sq hv hG₀ hε
  filter_upwards [htail, hα01] with ω hω_tail hω_α
  obtain ⟨T, hT⟩ := hω_tail ε hε
  refine ⟨T, fun t₀ ht₀ hM n => ?_⟩
  have hW : ∀ i n, |restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω| ≤ ε :=
    fun i n => hT i t₀ ht₀ n
  obtain ⟨heq, hcoord⟩ := box_invariant hx hτ_le hv hβ hF hG₀ hε hpar hω_α hM hW n
  have hg : 0 < boxProcess v G₀ ε x t₀ ω := boxRadius_pos hG₀ hε _ _
  exact ⟨heq, fun i => abs_le_of_box_invariant hv hg (hW i n) (hcoord i)⟩

/-- **Scaled-iterate lemma** (proof of Theorem 1: Lemma 2, eq. (15) and Lemma 3).

The square-step hypothesis `hα_sq` is a uniform bound: one deterministic `C` bounds every
squared-step partial sum of every coordinate, on a probability-one event. That is stronger
than almost-sure square summability, where each path's sum is finite but no common bound
need exist. The conclusion applies to each qualifying late start `t₀` (one with `t₀ ≥ T`
and `runMax v (fun s => x s ω) t₀ ≤ boxProcess v G₀ ε x t₀ ω`); the theorem does not assert
that such a start exists. -/
theorem ae_scaledIterate
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hF_meas : Measurable F)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + D)
    (hG₀ : 0 < G₀) (hε : 0 < ε) (hpar : (1 + ε) * (β * G₀ + D) ≤ G₀) :
    ∀ᵐ ω ∂μ, ∃ T, ∀ t₀ ≥ T, runMax v (fun s => x s ω) t₀ ≤ boxProcess v G₀ ε x t₀ ω →
      ∀ n, boxProcess v G₀ ε x (t₀ + n) ω = boxProcess v G₀ ε x t₀ ω ∧
        ∀ i, |x (t₀ + n) ω i| ≤ v i * ((1 + ε) * boxProcess v G₀ ε x t₀ ω) :=
  ae_scaledIterate_of_stronglyAdapted hx hτ_le
    (hx.stronglyAdapted hF_meas hx0 hα_adapted hw_meas hτ_meas hτ_le) hw_meas hα_adapted hw hα01
    hα_div hα_sq hv hβ hF hG₀ hε hpar

end Main

end Cslib.MachineLearning.StochasticApproximation.ScaledIterate
