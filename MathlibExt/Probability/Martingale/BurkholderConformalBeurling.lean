/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.BurkholderConformalPairing

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderConformal

/-!
# The Beurling scheme: the discrete heat extension as a conformal walk

A walk `W` on `z + hℤ[i]` moves by `h ε`, `ε` uniform on `{1, i, -1, -i}` (`walkPt`). The
discrete heat extension of `f : ℂ → ℂ` over `k` steps is `heatIt h f k = Aᵏ f`, where `A` is the
four-point average `latAvg`. Every function of `ε ∈ {1, i, -1, -i}` is a combination of the four
characters `1, ε, ε², ε̄`, so (`latAvg_add_stepH`)

`φ(z + h ε) = (A φ)(z) + h (a ε + b ε² + c ε̄)`,  `a, b, c = modeA, modeB, modeC h φ z`.

So `X_n = (A^{N-n} f)(W_n)` is the `X`-coordinate of the conformal scheme `beurScheme` whose
amplitudes after a history of length `n < N` are the modes of `A^{N-n-1} f` at `W_n`, and whose
`Y`-step is `κ a ε̄` (`pos_fst_beurScheme`); after `N` steps `X_N = f(W_N)`. For `f` bounded by
`M` and `L`-Lipschitz, `|X| ≤ M` on every history (maximum principle) and every amplitude is at
most `L` (`norm_modeA_le` etc., `lipschitz_heatIt`), so the R5 pairing bound applies
(`beurScheme_pairing_le`):

`|E Re(Y_N · conj g(W_N))| ≤ ((p-1)^p E|f(W_N)|^p + ε)^{1/p} (E|g(W_N)|^q)^{1/q} + ε`.

The one-step pairing of the `Y`-step with the `X`-step of a second function is
`(1/4) Σ_ε κ a ε̄ · conj(a' ε + b' ε² + c' ε̄) = κ a conj c'` (`avg_stepK_mul_conj_stepH`): the
transform pairs the `∂`-mode of `f` with the `∂̄`-mode of `g`, whose Fourier symbols give the
multiplier `ξ̄/ξ` of the Beurling transform in the limit (next rung, on the Fourier side).
Telescoped along the walk this is exact (`pathAvg_pair_beurScheme_final`):

`E Re(Y_N · conj g(W_N)) = h² Σ_{m<N} E Re(κ · a_m · conj c_m)`,
with `a_m = modeA(A^{N-m-1} f)(W_m)` and `c_m = modeC(A^{N-m-1} g)(W_m)`.

## Main results

* `latAvg_add_stepH`, `norm_heatIt_le`, `lipschitz_heatIt`, `norm_modeA_le`, `norm_modeB_le`,
  `norm_modeC_le`.
* `pos_fst_beurScheme`, `pos_fst_beurScheme_length`, `norm_pos_fst_beurScheme_le`.
* `beurScheme_amp`, `beurScheme_ampSq_le`, `beurScheme_pairing_le`.
* `avg_stepK_mul_conj_stepH`, `avg_re_pair_step`, `pathAvg_pair_beurScheme`,
  `pathAvg_pair_beurScheme_final`.
-/

open Complex ComplexConjugate

/-! ### The four-point average and its modes -/

/-- The four-point average `(A φ)(z) = (1/4) Σ_ε φ(z + h ε)`. -/
noncomputable def latAvg (h : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ j, φ (z + h * stepDir j)) / 4

/-- The discrete heat extension `Aᵏ φ`. -/
noncomputable def heatIt (h : ℝ) (φ : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => φ
  | k + 1 => latAvg h (heatIt h φ k)

/-- The `ε`-mode of `ε ↦ φ(z + h ε)`, divided by `h` (a discrete `∂φ`). -/
noncomputable def modeA (h : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ j, φ (z + h * stepDir j) * conj (stepDir j)) / (4 * h)

/-- The `ε²`-mode of `ε ↦ φ(z + h ε)`, divided by `h`. -/
noncomputable def modeB (h : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ j, φ (z + h * stepDir j) * conj (stepDir j) ^ 2) / (4 * h)

/-- The `ε̄`-mode of `ε ↦ φ(z + h ε)`, divided by `h` (a discrete `∂̄φ`). -/
noncomputable def modeC (h : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ j, φ (z + h * stepDir j) * stepDir j) / (4 * h)

/-- **Character expansion on `{1, i, -1, -i}`**: `φ(z + h ε) = (Aφ)(z) + h (a ε + b ε² + c ε̄)`. -/
lemma latAvg_add_stepH {h : ℝ} (hh : h ≠ 0) (φ : ℂ → ℂ) (z : ℂ) (k : Fin 4) :
    φ (z + h * stepDir k) =
      latAvg h φ z + h * stepH (modeA h φ z) (modeB h φ z) (modeC h φ z) k := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  obtain ⟨v, hv⟩ : ∃ v : Fin 4 → ℂ, ∀ j, φ (z + h * stepDir j) = v j := ⟨_, fun _ => rfl⟩
  simp only [latAvg, modeA, modeB, modeC, stepH, hv]
  fin_cases k <;> simp [Fin.sum_univ_four, stepDir] <;> field_simp <;> ring_nf <;>
    simp [I_sq] <;> ring

/-! ### Maximum principle and Lipschitz bounds -/

/-- The heat extension of a function bounded by `M` is bounded by `M`. -/
lemma norm_heatIt_le {M : ℝ} {φ : ℂ → ℂ} (hφ : ∀ z, ‖φ z‖ ≤ M) (h : ℝ) :
    ∀ (k : ℕ) (z : ℂ), ‖heatIt h φ k z‖ ≤ M
  | 0, z => hφ z
  | k + 1, z => by
    have hs : ‖∑ j, heatIt h φ k (z + h * stepDir j)‖ ≤ 4 * M := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j, ‖heatIt h φ k (z + h * stepDir j)‖ ≤ ∑ _j : Fin 4, M :=
            Finset.sum_le_sum fun j _ => norm_heatIt_le hφ h k _
        _ = 4 * M := by simp
    simp only [heatIt, latAvg, norm_div]
    rw [show ‖(4 : ℂ)‖ = 4 by simp, div_le_iff₀ (by norm_num)]
    linarith

/-- The heat extension of an `L`-Lipschitz function is `L`-Lipschitz. -/
lemma lipschitz_heatIt {L : ℝ} {φ : ℂ → ℂ} (hφ : ∀ w w', ‖φ w - φ w'‖ ≤ L * ‖w - w'‖)
    (h : ℝ) : ∀ (k : ℕ) (w w' : ℂ), ‖heatIt h φ k w - heatIt h φ k w'‖ ≤ L * ‖w - w'‖
  | 0, w, w' => hφ w w'
  | k + 1, w, w' => by
    have hs : ‖∑ j, (heatIt h φ k (w + h * stepDir j) - heatIt h φ k (w' + h * stepDir j))‖ ≤
        4 * (L * ‖w - w'‖) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _j : Fin 4, L * ‖w - w'‖ := Finset.sum_le_sum fun j _ => by
              have := lipschitz_heatIt hφ h k (w + h * stepDir j) (w' + h * stepDir j)
              rwa [add_sub_add_right_eq_sub] at this
        _ = 4 * (L * ‖w - w'‖) := by simp
    simp only [heatIt, latAvg, ← sub_div, ← Finset.sum_sub_distrib, norm_div]
    rw [show ‖(4 : ℂ)‖ = 4 by simp, div_le_iff₀ (by norm_num)]
    linarith

/-- A mode with mean-zero unimodular weights of an `L`-Lipschitz function is at most `L`. -/
lemma norm_mode_le {h L : ℝ} (hL : 0 ≤ L) {φ : ℂ → ℂ}
    (hφ : ∀ w w', ‖φ w - φ w'‖ ≤ L * ‖w - w'‖) (z : ℂ) (w : Fin 4 → ℂ)
    (hw0 : ∑ j, w j = 0) (hw1 : ∀ j, ‖w j‖ ≤ 1) :
    ‖(∑ j, φ (z + h * stepDir j) * w j) / (4 * h)‖ ≤ L := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [hL]
  have e : ∑ j, φ (z + h * stepDir j) * w j = ∑ j, (φ (z + h * stepDir j) - φ z) * w j := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw0, mul_zero, sub_zero]
  have hs : ‖∑ j, (φ (z + h * stepDir j) - φ z) * w j‖ ≤ 4 * (L * |h|) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j : Fin 4, L * |h| := Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            have h1 := hφ (z + h * stepDir j) z
            rw [add_sub_cancel_left, norm_mul, norm_stepDir, Complex.norm_real,
              Real.norm_eq_abs, mul_one] at h1
            calc _ ≤ (L * |h|) * 1 := mul_le_mul h1 (hw1 j) (norm_nonneg _) (by positivity)
              _ = L * |h| := mul_one _
      _ = 4 * (L * |h|) := by simp
  have h4 : ‖(4 * (h : ℂ))‖ = 4 * |h| := by simp
  rw [e, norm_div, h4, div_le_iff₀ (by positivity)]
  linarith

/-- The `ε`-mode of an `L`-Lipschitz function is at most `L`. -/
lemma norm_modeA_le {h L : ℝ} (hL : 0 ≤ L) {φ : ℂ → ℂ}
    (hφ : ∀ w w', ‖φ w - φ w'‖ ≤ L * ‖w - w'‖) (z : ℂ) : ‖modeA h φ z‖ ≤ L :=
  norm_mode_le hL hφ z _ (by simp [Fin.sum_univ_four, stepDir])
    fun j => by simp [norm_stepDir]

/-- The `ε²`-mode of an `L`-Lipschitz function is at most `L`. -/
lemma norm_modeB_le {h L : ℝ} (hL : 0 ≤ L) {φ : ℂ → ℂ}
    (hφ : ∀ w w', ‖φ w - φ w'‖ ≤ L * ‖w - w'‖) (z : ℂ) : ‖modeB h φ z‖ ≤ L :=
  norm_mode_le hL hφ z _ (by simp [Fin.sum_univ_four, stepDir])
    fun j => by simp [norm_stepDir]

/-- The `ε̄`-mode of an `L`-Lipschitz function is at most `L`. -/
lemma norm_modeC_le {h L : ℝ} (hL : 0 ≤ L) {φ : ℂ → ℂ}
    (hφ : ∀ w w', ‖φ w - φ w'‖ ≤ L * ‖w - w'‖) (z : ℂ) : ‖modeC h φ z‖ ≤ L :=
  norm_mode_le hL hφ z _ (by simp [Fin.sum_univ_four, stepDir])
    fun j => by simp [norm_stepDir]

/-! ### The walk and the scheme -/

/-- The lattice walk `W` after history `σ` (newest step first), started at `z`. -/
noncomputable def walkPt (h : ℝ) (z : ℂ) : List (Fin 4) → ℂ
  | [] => z
  | j :: σ => walkPt h z σ + h * stepDir j

/-- The Beurling scheme of `f` over `N` steps with transform constant `κ`, started at `W₀ = z`:
before step `n < N` the amplitudes are the modes of `A^{N-n-1} f` at `W_n`; after `N` steps the
walk stops moving. -/
noncomputable def beurScheme (h : ℝ) (N : ℕ) (f : ℂ → ℂ) (κ z : ℂ) : ConfScheme where
  α σ := if σ.length < N then modeA h (heatIt h f (N - σ.length - 1)) (walkPt h z σ) else 0
  β σ := if σ.length < N then modeB h (heatIt h f (N - σ.length - 1)) (walkPt h z σ) else 0
  γ σ := if σ.length < N then modeC h (heatIt h f (N - σ.length - 1)) (walkPt h z σ) else 0
  κ _ := κ

/-- **The `X`-coordinate is the heat extension along the walk**: `X_n = (A^{N-n} f)(W_n)`. -/
theorem pos_fst_beurScheme {h : ℝ} (hh : h ≠ 0) (N : ℕ) (f : ℂ → ℂ) (κ z : ℂ) :
    ∀ σ : List (Fin 4), σ.length ≤ N →
      ((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).1 =
        heatIt h f (N - σ.length) (walkPt h z σ)
  | [], _ => by simp [ConfScheme.pos, walkPt]
  | j :: σ, hσ => by
    have hlt : σ.length < N := by simp at hσ; omega
    have ih := pos_fst_beurScheme hh N f κ z σ hlt.le
    obtain ⟨k, hk⟩ : ∃ k, N - σ.length = k + 1 := ⟨N - σ.length - 1, by omega⟩
    have hk1 : N - σ.length - 1 = k := by omega
    have hk2 : N - (j :: σ).length = k := by simp; omega
    simp only [ConfScheme.pos, ConfScheme.step]
    rw [ih]
    simp only [beurScheme, hlt, ↓reduceIte, walkPt]
    rw [hk1, hk2, hk, heatIt]
    exact (latAvg_add_stepH hh _ _ j).symm

/-- After `N` steps, `X_N = f(W_N)`. -/
theorem pos_fst_beurScheme_length {h : ℝ} (hh : h ≠ 0) (N : ℕ) (f : ℂ → ℂ) (κ z : ℂ)
    (σ : List (Fin 4)) (hσ : σ.length = N) :
    ((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).1 = f (walkPt h z σ) := by
  rw [pos_fst_beurScheme hh N f κ z σ hσ.le, hσ, Nat.sub_self]
  rfl

/-- **Maximum principle along the scheme**: if `|f| ≤ M` then `|X| ≤ M` on every history. -/
theorem norm_pos_fst_beurScheme_le {h : ℝ} (hh : h ≠ 0) {M : ℝ} {f : ℂ → ℂ}
    (hf : ∀ w, ‖f w‖ ≤ M) (N : ℕ) (κ z : ℂ) :
    ∀ σ : List (Fin 4), ‖((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).1‖ ≤ M
  | [] => by simpa [ConfScheme.pos] using norm_heatIt_le hf h N z
  | j :: σ => by
    by_cases hlt : σ.length < N
    · rw [pos_fst_beurScheme hh N f κ z (j :: σ) (by simp; omega)]
      exact norm_heatIt_le hf h _ _
    · have e : ((beurScheme h N f κ z).pos h (heatIt h f N z, 0) (j :: σ)).1 =
          ((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).1 := by
        simp [ConfScheme.pos, ConfScheme.step, beurScheme, hlt, stepH]
      rw [e]
      exact norm_pos_fst_beurScheme_le hh hf N κ z σ

/-- The amplitudes of the Beurling scheme of an `L`-Lipschitz `f` are at most `L` each. -/
theorem beurScheme_amp {h L : ℝ} (hL : 0 ≤ L) {f : ℂ → ℂ}
    (hf : ∀ w w', ‖f w - f w'‖ ≤ L * ‖w - w'‖) (N : ℕ) (κ z : ℂ) (σ : List (Fin 4)) :
    ‖(beurScheme h N f κ z).α σ‖ ≤ L ∧ ‖(beurScheme h N f κ z).β σ‖ ≤ L ∧
      ‖(beurScheme h N f κ z).γ σ‖ ≤ L := by
  have hk := lipschitz_heatIt hf h (N - σ.length - 1)
  simp only [beurScheme]
  split_ifs
  · exact ⟨norm_modeA_le hL hk _, norm_modeB_le hL hk _, norm_modeC_le hL hk _⟩
  · simp [hL]

/-- The squared amplitude of the Beurling scheme is at most `(3 + |κ|²) L²`. -/
theorem beurScheme_ampSq_le {h L : ℝ} (hL : 0 ≤ L) {f : ℂ → ℂ}
    (hf : ∀ w w', ‖f w - f w'‖ ≤ L * ‖w - w'‖) (N : ℕ) (κ z : ℂ) (σ : List (Fin 4)) :
    (beurScheme h N f κ z).ampSq σ ≤ (3 + ‖κ‖ ^ 2) * L ^ 2 := by
  obtain ⟨ha, hb, hc⟩ := beurScheme_amp (h := h) hL hf N κ z σ
  have ha2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hc2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  have hκ : (beurScheme h N f κ z).κ σ = κ := rfl
  simp only [ConfScheme.ampSq, hκ]
  nlinarith [sq_nonneg ‖κ‖]

/-! ### Pairing -/

/-- `pathAvg n` only sees histories of length `n`. -/
lemma pathAvg_congr (n : ℕ) {f g : List (Fin 4) → ℝ}
    (hfg : ∀ σ : List (Fin 4), σ.length = n → f σ = g σ) : pathAvg n f = pathAvg n g :=
  le_antisymm (pathAvg_mono n fun σ hσ => (hfg σ hσ).le)
    (pathAvg_mono n fun σ hσ => (hfg σ hσ).ge)

/-- **The R5 pairing bound for the Beurling scheme.** For `p ≥ 2` with conjugate `q`, bounds
`M` and `L` on `f` and its Lipschitz constant, `K` on `g`, a time `T ≥ 0`, a transform constant
in the sharp range `p|κ|² ≤ 2(p-1)` and `ε > 0`, there is `δ > 0` such that for `0 < |h| ≤ δ`,
`N h² = T` and every start `z`:
`|E Re(Y_N · conj g(W_N))| ≤ ((p-1)^p E|f(W_N)|^p + ε)^{1/p} (E|g(W_N)|^q)^{1/q} + ε`. -/
theorem beurScheme_pairing_le {p q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q)
    {L M K T : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K) (hT : 0 ≤ T) {κ : ℂ}
    (hκ : p * ‖κ‖ ^ 2 ≤ 2 * (p - 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f g : ℂ → ℂ, (∀ w, ‖f w‖ ≤ M) → (∀ w w', ‖f w - f w'‖ ≤ L * ‖w - w'‖) →
      (∀ w, ‖g w‖ ≤ K) → ∀ h : ℝ, h ≠ 0 → |h| ≤ δ → ∀ N : ℕ, N * h ^ 2 = T → ∀ z : ℂ,
        |pathAvg N (fun σ => (((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2 *
            conj (g (walkPt h z σ))).re)| ≤
          ((p - 1) ^ p * pathAvg N (fun σ => ‖f (walkPt h z σ)‖ ^ p) + ε) ^ (1 / p) *
            pathAvg N (fun σ => ‖g (walkPt h z σ)‖ ^ q) ^ (1 / q) + ε := by
  obtain ⟨δ, hδ, H⟩ := abs_pathAvg_pairing_le (L := 3 * L + ‖κ‖ * L) (M := M)
    (A := (3 + ‖κ‖ ^ 2) * L ^ 2) (K := K) hp hpq hM (by positivity) hK hT hε
  refine ⟨δ, hδ, fun f g hfM hfL hgK h hh hhδ N hN z => ?_⟩
  have hX := H (beurScheme h N f κ z) (heatIt h f N z) h hhδ (norm_heatIt_le hfM h N z)
    (fun σ => by
      obtain ⟨ha, hb, hc⟩ := beurScheme_amp (h := h) hL hfL N κ z σ
      have hκσ : (beurScheme h N f κ z).κ σ = κ := rfl
      refine ⟨by linarith [mul_nonneg (norm_nonneg κ) hL], ?_, by rw [hκσ]; exact hκ⟩
      rw [hκσ]
      nlinarith [norm_nonneg κ, norm_nonneg ((beurScheme h N f κ z).α σ)])
    (beurScheme_ampSq_le hL hfL N κ z) (norm_pos_fst_beurScheme_le hh hfM N κ z)
    (fun σ => g (walkPt h z σ)) (fun σ => hgK _) N hN
  rwa [pathAvg_congr N
    (f := fun σ => ‖((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).1‖ ^ p)
    (g := fun σ => ‖f (walkPt h z σ)‖ ^ p)
    (fun σ hσ => by rw [pos_fst_beurScheme_length hh N f κ z σ hσ])] at hX

/-- **One-step pairing**: the `Y`-step `κ a ε̄` against the `X`-step `a' ε + b' ε² + c' ε̄` of a
second function averages to `κ a conj c'` (the `∂`-mode of `f` against the `∂̄`-mode of `g`). -/
lemma avg_stepK_mul_conj_stepH (κ a a' b' c' : ℂ) :
    (∑ j, stepK κ a j * conj (stepH a' b' c' j)) / 4 = κ * a * conj c' := by
  simp [Fin.sum_univ_four, stepK, stepH, stepDir, map_add, map_mul]
  ring_nf
  simp [I_sq]
  ring

/-- One step of the pairing `Re(Y conj G)`: the cross terms average out, leaving
`h² Re(κ a c̄')`. -/
lemma avg_re_pair_step (Y G κ a a' b' c' : ℂ) (h : ℝ) :
    (∑ j, ((Y + h * stepK κ a j) * conj (G + h * stepH a' b' c' j)).re) / 4 =
      (Y * conj G).re + h ^ 2 * (κ * a * conj c').re := by
  have e : ∑ j, (Y + h * stepK κ a j) * conj (G + h * stepH a' b' c' j) =
      4 * (Y * conj G) + 4 * ((h : ℂ) ^ 2 * (κ * a * conj c')) := by
    simp [Fin.sum_univ_four, stepK, stepH, stepDir, map_add, map_mul]
    ring_nf
    simp [I_sq]
    ring
  rw [← Complex.re_sum, e]
  simp [Complex.mul_re, ← Complex.ofReal_pow]
  ring

/-- **The exact discrete pairing**, telescoped: for `n ≤ N`,
`E Re(Y_n · conj (A^{N-n} g)(W_n)) = h² Σ_{m<n} E Re(κ · modeA(A^{N-m-1} f)(W_m) ·
conj modeC(A^{N-m-1} g)(W_m))`. At `n = N` the left side is `E Re(Y_N · conj g(W_N))`. -/
theorem pathAvg_pair_beurScheme {h : ℝ} (hh : h ≠ 0) (N : ℕ) (f g : ℂ → ℂ) (κ z : ℂ) :
    ∀ n ≤ N, pathAvg n (fun σ => (((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2 *
        conj (heatIt h g (N - n) (walkPt h z σ))).re) =
      h ^ 2 * ∑ m ∈ Finset.range n, pathAvg m (fun σ =>
        (κ * modeA h (heatIt h f (N - m - 1)) (walkPt h z σ) *
          conj (modeC h (heatIt h g (N - m - 1)) (walkPt h z σ))).re)
  | 0, _ => by simp [pathAvg, ConfScheme.pos]
  | n + 1, hn => by
    have ih := pathAvg_pair_beurScheme hh N f g κ z n (by omega)
    rw [Finset.sum_range_succ, mul_add, ← ih, ← pathAvg_mul_const, ← pathAvg_add]
    simp only [pathAvg]
    refine pathAvg_congr n fun σ hσ => ?_
    have hlt : σ.length < N := by omega
    obtain ⟨k, hk⟩ : ∃ k, N - n = k + 1 := ⟨N - n - 1, by omega⟩
    have hk1 : N - n - 1 = k := by omega
    have hk2 : N - (n + 1) = k := by omega
    have hσ' : N - σ.length - 1 = k := by omega
    simp only [ConfScheme.pos, ConfScheme.step, beurScheme, hlt, ↓reduceIte, walkPt, hσ', hk2,
      hk, heatIt, Nat.add_sub_cancel]
    simp only [latAvg_add_stepH hh (heatIt h g k)]
    exact avg_re_pair_step _ _ _ _ _ _ _ h

/-- The pairing at the final time: `E Re(Y_N · conj g(W_N))` as an exact sum of mode pairings. -/
theorem pathAvg_pair_beurScheme_final {h : ℝ} (hh : h ≠ 0) (N : ℕ) (f g : ℂ → ℂ) (κ z : ℂ) :
    pathAvg N (fun σ => (((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2 *
        conj (g (walkPt h z σ))).re) =
      h ^ 2 * ∑ m ∈ Finset.range N, pathAvg m (fun σ =>
        (κ * modeA h (heatIt h f (N - m - 1)) (walkPt h z σ) *
          conj (modeC h (heatIt h g (N - m - 1)) (walkPt h z σ))).re) := by
  simpa [Nat.sub_self, heatIt] using pathAvg_pair_beurScheme hh N f g κ z N le_rfl

end MathlibExt.Probability.Martingale.BurkholderConformal
