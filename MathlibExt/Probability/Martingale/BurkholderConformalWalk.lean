/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.BurkholderConformalStep

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderConformal

/-!
# The conformal walk, stopped at the exit of a ball, and the summed estimate

A *conformal scheme* chooses, after every history `σ` of `{1, i, -1, -i}`-steps (newest step
first), the amplitudes `α σ, β σ, γ σ` of the `X`-increment and the transform constant `κ σ`;
the walk then moves by `h · stepH (α σ) (β σ) (γ σ) j` in `X` and `h · stepK (κ σ) (α σ) j` in
`Y`, with `j` uniform on `Fin 4` (`ConfScheme.pos`). Averages over the `4ⁿ` histories of
length `n` are `pathAvg`, defined by the tower property, so no measure theory is needed.

The walk stopped at the exit of the ball of radius `R` (`ConfScheme.stopped`) freezes at the
first position outside the ball. Every unfrozen position is in the ball, so the per-step
estimate `sum_smoothU_step_le` applies at every step, and a frozen step changes nothing:

`pathAvg N (U_η ∘ stopped walk) ≤ U_η(z₀) + N ε h²/2`  (`pathAvg_stopped_le`),

for `|h| ≤ δ(p, η, R, ε)`, every scheme with amplitudes bounded by `R` and `p|κ|² ≤ 2(p-1)`, and
every `N`. With `N h² = T` the error is `ε T/2`, `ε` arbitrary (`pathAvg_stopped_le_time`).
On histories that never left the ball the stopped walk is the walk (`stopped_fst_of_alive`).

## Main results

* `pathAvg_mono`, `pathAvg_add_const`, `pathAvg_const`.
* `stopped_inBall`, `stopped_fst_of_alive`, `alive_of_alive_cons`.
* `pathAvg_stopped_le`, `pathAvg_stopped_le_time`.
* `abs_bjΦ_le`, `abs_smoothU_le`: the growth bound `|U_η| ≤ (p-1)(a+b)^p` for the tail.
-/

open Complex ComplexConjugate

/-! ### Averages over histories -/

/-- The average of `f σ` over the `4ⁿ` histories `σ` of length `n` (newest step first),
defined by the tower property. -/
noncomputable def pathAvg : ℕ → (List (Fin 4) → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => pathAvg n fun σ => (∑ j, f (j :: σ)) / 4

lemma pathAvg_mono : ∀ (n : ℕ) {f g : List (Fin 4) → ℝ},
    (∀ σ : List (Fin 4), σ.length = n → f σ ≤ g σ) → pathAvg n f ≤ pathAvg n g
  | 0, _, _, h => h [] rfl
  | n + 1, f, g, h => pathAvg_mono n fun σ hσ => by
      gcongr with j _
      exact h _ (by simp [hσ])

lemma pathAvg_add_const : ∀ (n : ℕ) (f : List (Fin 4) → ℝ) (c : ℝ),
    pathAvg n (fun σ => f σ + c) = pathAvg n f + c
  | 0, _, _ => rfl
  | n + 1, f, c => by
      simp only [pathAvg]
      have : (fun σ => (∑ j, (f (j :: σ) + c)) / 4) =
          fun σ => (∑ j, f (j :: σ)) / 4 + c := by
        funext σ
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      rw [this, pathAvg_add_const n _ c]

lemma pathAvg_const (n : ℕ) (c : ℝ) : pathAvg n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pathAvg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (4 : ℕ) * c / 4 = c by push_cast; ring, ih]

/-! ### The scheme and its walk -/

/-- A conformal scheme: amplitudes of the `X`-step and the transform constant, as functions of
the history (newest step first). -/
structure ConfScheme where
  /-- Amplitude of the `ε`-mode of the `X`-step (the mode that `Y` transforms). -/
  α : List (Fin 4) → ℂ
  /-- Amplitude of the `ε²`-mode of the `X`-step. -/
  β : List (Fin 4) → ℂ
  /-- Amplitude of the `ε̄`-mode of the `X`-step. -/
  γ : List (Fin 4) → ℂ
  /-- The transform constant: the `Y`-step is `κ α ε̄`. -/
  κ : List (Fin 4) → ℂ

namespace ConfScheme

variable (S : ConfScheme) (h : ℝ)

/-- One step of size `h` from `z` after history `σ`, in direction `stepDir j`. -/
noncomputable def step (σ : List (Fin 4)) (z : ℂ × ℂ) (j : Fin 4) : ℂ × ℂ :=
  (z.1 + h * stepH (S.α σ) (S.β σ) (S.γ σ) j, z.2 + h * stepK (S.κ σ) (S.α σ) j)

/-- The position `(X, Y)` of the walk after history `σ`, started at `z₀`. -/
noncomputable def pos (z₀ : ℂ × ℂ) : List (Fin 4) → ℂ × ℂ
  | [] => z₀
  | j :: σ => S.step h σ (pos z₀ σ) j

/-- `z` lies in the closed ball of radius `R` (both coordinates). -/
abbrev InBall (R : ℝ) (z : ℂ × ℂ) : Prop := ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R

open Classical in
/-- The walk stopped at the exit of the ball of radius `R`: the position, and whether the walk
is still alive (has stayed in the ball so far). A dead walk is frozen. -/
noncomputable def stopped (R : ℝ) (z₀ : ℂ × ℂ) : List (Fin 4) → (ℂ × ℂ) × Bool
  | [] => (z₀, decide (InBall R z₀))
  | j :: σ =>
    if (stopped R z₀ σ).2 then
      (S.step h σ (stopped R z₀ σ).1 j, decide (InBall R (S.step h σ (stopped R z₀ σ).1 j)))
    else stopped R z₀ σ

variable {S h} {R : ℝ} {z₀ : ℂ × ℂ}

/-- An alive stopped walk is in the ball. -/
lemma stopped_inBall : ∀ σ : List (Fin 4), (S.stopped h R z₀ σ).2 = true →
    InBall R (S.stopped h R z₀ σ).1
  | [], hb => by simpa [stopped] using hb
  | j :: σ, hb => by
      by_cases hσ : (S.stopped h R z₀ σ).2 = true
      · simp only [stopped, hσ, ↓reduceIte] at hb ⊢
        simpa using hb
      · simp only [stopped, hσ] at hb ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        exact absurd hb hσ

/-- A walk alive after `j :: σ` was alive after `σ`. -/
lemma alive_of_alive_cons (j : Fin 4) (σ : List (Fin 4))
    (hb : (S.stopped h R z₀ (j :: σ)).2 = true) : (S.stopped h R z₀ σ).2 = true := by
  by_contra hσ
  simp only [stopped, hσ] at hb
  simp only [↓reduceIte] at hb
  exact hσ hb

/-- On a history that never left the ball, the stopped walk is the walk. -/
lemma stopped_fst_of_alive : ∀ σ : List (Fin 4), (S.stopped h R z₀ σ).2 = true →
    (S.stopped h R z₀ σ).1 = S.pos h z₀ σ
  | [], _ => by simp [stopped, pos]
  | j :: σ, hb => by
      have hσ := alive_of_alive_cons j σ hb
      simp only [stopped, hσ, ↓reduceIte, pos]
      rw [stopped_fst_of_alive σ hσ]

end ConfScheme

open ConfScheme

/-! ### The summed estimate -/

/-- **Summed estimate for the stopped conformal walk.** For `|h| ≤ δ(p, η, R, ε)`, every scheme
whose amplitudes satisfy `|α| + |β| + |γ| ≤ R`, `|κ||α| ≤ R` and the sharp
Bañuelos–Janakiraman range `p|κ|² ≤ 2(p-1)` while the walk is alive, and every `N`, the average
of `U_η` over the walk stopped at the exit of the ball of radius `R` after `N` steps is at most
`U_η(z₀) + N ε h²/2`. -/
theorem pathAvg_stopped_le {p η : ℝ} (hp : 2 ≤ p) (hη : η ≠ 0) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : ConfScheme) (z₀ : ℂ × ℂ) (h : ℝ), |h| ≤ δ →
      (∀ σ, (S.stopped h R z₀ σ).2 = true →
        ‖S.α σ‖ + ‖S.β σ‖ + ‖S.γ σ‖ ≤ R ∧ ‖S.κ σ‖ * ‖S.α σ‖ ≤ R ∧
          p * ‖S.κ σ‖ ^ 2 ≤ 2 * (p - 1)) → ∀ N : ℕ,
        pathAvg N (fun σ => smoothU p η (S.stopped h R z₀ σ).1.1 (S.stopped h R z₀ σ).1.2) ≤
          smoothU p η z₀.1 z₀.2 + N * (ε * h ^ 2 / 2) := by
  obtain ⟨δ, hδ, hstep⟩ := sum_smoothU_step_le hp hη R hε
  refine ⟨δ, hδ, fun S z₀ h hh hA N => ?_⟩
  set F : List (Fin 4) → ℝ :=
    fun σ => smoothU p η (S.stopped h R z₀ σ).1.1 (S.stopped h R z₀ σ).1.2 with hF
  have one : ∀ σ : List (Fin 4), (∑ j, F (j :: σ)) / 4 ≤ F σ + ε * h ^ 2 / 2 := by
    intro σ
    by_cases hσ : (S.stopped h R z₀ σ).2 = true
    · have hb := stopped_inBall σ hσ
      obtain ⟨h1, h2, h3⟩ := hA σ hσ
      have := hstep (S.stopped h R z₀ σ).1.1 (S.stopped h R z₀ σ).1.2 (S.α σ) (S.β σ) (S.γ σ)
        (S.κ σ) hb.1 hb.2 h1 h2 h3 h hh
      simpa only [hF, stopped, hσ, ↓reduceIte, ConfScheme.step] using this
    · have : ∀ j, F (j :: σ) = F σ := fun j => by simp only [hF, stopped, hσ]; simp
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : 0 ≤ ε * h ^ 2 / 2 := by positivity
      push_cast
      linarith
  induction N with
  | zero => simp [hF, pathAvg, stopped]
  | succ N ih =>
    calc pathAvg (N + 1) F = pathAvg N fun σ => (∑ j, F (j :: σ)) / 4 := rfl
      _ ≤ pathAvg N fun σ => F σ + ε * h ^ 2 / 2 := pathAvg_mono N fun σ _ => one σ
      _ = pathAvg N F + ε * h ^ 2 / 2 := pathAvg_add_const N F _
      _ ≤ smoothU p η z₀.1 z₀.2 + (N + 1 : ℕ) * (ε * h ^ 2 / 2) := by push_cast; linarith

/-- The summed estimate at time `T = N h²`: the error is `ε T/2`, with `ε` arbitrary. -/
theorem pathAvg_stopped_le_time {p η : ℝ} (hp : 2 ≤ p) (hη : η ≠ 0) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : ConfScheme) (z₀ : ℂ × ℂ) (h : ℝ), |h| ≤ δ →
      (∀ σ, (S.stopped h R z₀ σ).2 = true →
        ‖S.α σ‖ + ‖S.β σ‖ + ‖S.γ σ‖ ≤ R ∧ ‖S.κ σ‖ * ‖S.α σ‖ ≤ R ∧
          p * ‖S.κ σ‖ ^ 2 ≤ 2 * (p - 1)) → ∀ (N : ℕ) (T : ℝ), N * h ^ 2 = T →
        pathAvg N (fun σ => smoothU p η (S.stopped h R z₀ σ).1.1 (S.stopped h R z₀ σ).1.2) ≤
          smoothU p η z₀.1 z₀.2 + ε * T / 2 := by
  obtain ⟨δ, hδ, H⟩ := pathAvg_stopped_le hp hη R hε
  refine ⟨δ, hδ, fun S z₀ h hh hA N T hT => ?_⟩
  have := H S z₀ h hh hA N
  rw [← hT]
  linarith

/-! ### Growth of `U_η`, for the tail outside the ball -/

/-- `|Φ(a, b)| ≤ (p - 1)(a + b)^p` for `a, b ≥ 0`, `p ≥ 2`. -/
lemma abs_bjΦ_le {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |bjΦ p a b| ≤ (p - 1) * (a + b) ^ p := by
  have hab : 0 ≤ a + b := by linarith
  have hpow : (a + b) ^ p = (a + b) ^ (p - 1) * (a + b) := by
    rw [← Real.rpow_add_one' hab (by linarith : p - 1 + 1 ≠ 0)]
    congr 1
    ring
  have h1 : |b - (p - 1) * a| ≤ (p - 1) * (a + b) := by
    rw [abs_le]
    constructor <;> nlinarith
  unfold bjΦ
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hab _), hpow]
  calc |b - (p - 1) * a| * (a + b) ^ (p - 1) ≤ (p - 1) * (a + b) * (a + b) ^ (p - 1) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hab _)
    _ = (p - 1) * ((a + b) ^ (p - 1) * (a + b)) := by ring

/-- `|U_η(x, y)| ≤ (p - 1)(√(|x|² + η²) + √(|y|² + η²))^p`. -/
lemma abs_smoothU_le {p : ℝ} (hp : 2 ≤ p) (η : ℝ) (x y : ℂ) :
    |smoothU p η x y| ≤ (p - 1) * (smoothNorm η x + smoothNorm η y) ^ p :=
  abs_bjΦ_le hp (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end MathlibExt.Probability.Martingale.BurkholderConformal
