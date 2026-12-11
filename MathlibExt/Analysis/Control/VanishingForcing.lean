/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed

/-!
# Vanishing forcing of a stable system, and finite cost under detectability

This module proves that a convergent discrete-time linear system driven by forcing
tending to zero has every trajectory tending to zero, and that a detectable system
with summable output-plus-control cost has its state tending to zero. The first part
proceeds by an N-step contraction: entrywise decay of the matrix powers yields a power
with small entries, hence a uniform norm contraction over N steps, and each of the N
interleaved subsequences tends to zero by a scalar contraction lemma. The second part
rewrites the dynamics about a stabilizing observer gain and applies the
vanishing-forcing lemma over `ℝ` (the first part, proved here for any `RCLike`
field), using coercivity of the positive definite control weight on the unit sphere.

## Main results

* `tendsto_zero_of_vanishing_forcing_and_detectable_finite_cost`:
  vanishing forcing of a stable system, and finite cost under detectability.

Source: Sontag, *Mathematical Control Theory*, 2nd ed., Springer, 1998, Section 7.3,
for the decaying-input result; the extension to every initial state and the
finite-cost implication for arbitrary controls are derived here.
-/

open Filter Matrix
open scoped Topology

@[expose] public section

namespace MathlibExt.Analysis.Control.VanishingForcingWanted

private theorem tendsto_zero_of_contraction_add_vanishing {a e : ℕ → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (ha0 : ∀ j, 0 ≤ a j) (he0 : ∀ j, 0 ≤ e j)
    (hrec : ∀ j, a (j + 1) ≤ q * a j + e j) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hq10 : (0 : ℝ) < 1 - q := sub_pos.mpr hq1
  have hE : (0 : ℝ) < ε / 2 * (1 - q) := mul_pos (half_pos hε) hq10
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp he _ hE
  have hbound : ∀ m, a (J + m) ≤ q ^ m * a J + ε / 2 := by
    intro m
    induction m with
    | zero => simpa using le_add_of_nonneg_right (a := a J) (half_pos hε).le
    | succ m ih =>
      have h1 : J + (m + 1) = (J + m) + 1 := by ring
      have h2 : e (J + m) ≤ ε / 2 * (1 - q) := by
        have h3 := hJ (J + m) (Nat.le_add_right J m)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (he0 _)] at h3
        exact le_of_lt h3
      calc a (J + (m + 1)) = a ((J + m) + 1) := by rw [h1]
        _ ≤ q * a (J + m) + e (J + m) := hrec _
        _ ≤ q * (q ^ m * a J + ε / 2) + ε / 2 * (1 - q) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hq0) h2
        _ = q ^ (m + 1) * a J + ε / 2 := by ring
  have hpow : Tendsto (fun m : ℕ => q ^ m * a J) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (a J)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hpow _ (half_pos hε)
  refine ⟨J + M₀, fun k hk => ?_⟩
  have hJk : J ≤ k := by omega
  have hkm : M₀ ≤ k - J := by omega
  have hkk : k = J + (k - J) := (Nat.add_sub_cancel' hJk).symm
  have h4 := hM₀ (k - J) hkm
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (pow_nonneg hq0 _) (ha0 _))] at h4
  have h6 : a k ≤ q ^ (k - J) * a J + ε / 2 := by
    conv_lhs => rw [hkk]
    exact hbound (k - J)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 k)]
  linarith

private theorem exists_forcing_nstep {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n 𝕜) (x v : ℕ → n → 𝕜)
    (hx : ∀ k, x (k + 1) = M.mulVec (x k) + v k) (hv : Tendsto v atTop (𝓝 0))
    (N : ℕ) :
    ∃ w : ℕ → n → 𝕜, (∀ t, x (t + N) = (M ^ N).mulVec (x t) + w t) ∧
      Tendsto w atTop (𝓝 0) := by
  induction N with
  | zero =>
    refine ⟨0, fun t => ?_, tendsto_const_nhds⟩
    simp [Matrix.one_mulVec]
  | succ N ih =>
    obtain ⟨wN, hwN, hwN0⟩ := ih
    have hshift : Tendsto (fun t => v (t + N)) atTop (𝓝 0) :=
      hv.comp (tendsto_add_atTop_nat N)
    have hmul : ∀ (B : Matrix n n 𝕜) (y : ℕ → n → 𝕜),
        Tendsto y atTop (𝓝 0) → Tendsto (fun t => B.mulVec (y t)) atTop (𝓝 0) := by
      intro B y hy
      simpa [Function.comp_def] using
        ((continuous_const.matrix_mulVec continuous_id).tendsto 0).comp hy
    refine ⟨fun t => M.mulVec (wN t) + v (t + N), fun t => ?_, ?_⟩
    · have h1 : t + (N + 1) = (t + N) + 1 := by ring
      rw [h1, hx, hwN, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ']
      exact add_assoc _ _ _
    · simpa using (hmul M wN hwN0).add hshift

private theorem tendsto_zero_of_vanishing_forcing {𝕜 : Type*} [RCLike 𝕜] {n : Type*}
    [Fintype n] [DecidableEq n] (M : Matrix n n 𝕜) (x v : ℕ → n → 𝕜)
    (hM : Tendsto (fun k : ℕ => M ^ k) atTop (𝓝 0))
    (hx : ∀ k, x (k + 1) = M.mulVec (x k) + v k)
    (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  by_cases hne : Nonempty n
  · have hcard : 0 < Fintype.card n := Fintype.card_pos_iff.mpr hne
    have hcard' : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hcard
    have hMij : ∀ i j, Tendsto (fun k : ℕ => (M ^ k) i j) atTop (𝓝 0) :=
      fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i) j
    have hε : (0 : ℝ) < 1 / (2 * Fintype.card n) :=
      div_pos zero_lt_one (mul_pos (by norm_num) hcard')
    have hEv : ∀ᶠ k in atTop, ∀ i j, ‖(M ^ k) i j‖ < 1 / (2 * Fintype.card n) := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      have hnij : Tendsto (fun k : ℕ => ‖(M ^ k) i j‖) atTop (𝓝 0) := by
        simpa using (hMij i j).norm
      exact hnij.eventually (eventually_lt_nhds hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
    set S := N + 1 with hSdef
    have hSpos : 0 < S := by omega
    have hNS : N ≤ S := by omega
    have hbound : ∀ i j, ‖(M ^ S) i j‖ ≤ 1 / (2 * Fintype.card n) :=
      fun i j => le_of_lt (hN S hNS i j)
    have hcontr : ∀ y : n → 𝕜, ‖(M ^ S).mulVec y‖ ≤ 1 / 2 * ‖y‖ := by
      intro y
      have hnn : (0 : ℝ) ≤ 1 / 2 * ‖y‖ := by positivity
      rw [pi_norm_le_iff_of_nonneg hnn]
      intro i
      have hsum : ((M ^ S).mulVec y) i = ∑ j, (M ^ S) i j * y j := by
        simp [Matrix.mulVec, dotProduct]
      rw [hsum]
      have hcardne : (Fintype.card n : ℝ) ≠ 0 := ne_of_gt hcard'
      have h2card : (2 : ℝ) * Fintype.card n ≠ 0 := mul_ne_zero (by norm_num) hcardne
      calc ‖∑ j, (M ^ S) i j * y j‖ ≤ ∑ j, ‖(M ^ S) i j * y j‖ :=
            norm_sum_le Finset.univ _
        _ = ∑ j, ‖(M ^ S) i j‖ * ‖y j‖ := by simp [norm_mul]
        _ ≤ ∑ _ : n, (1 / (2 * Fintype.card n)) * ‖y‖ := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul (hbound i j) (norm_le_pi_norm y j) (norm_nonneg _)
              (le_trans (norm_nonneg _) (hbound i j))
        _ = 1 / 2 * ‖y‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp
    obtain ⟨w, hwdecomp, hw0⟩ := exists_forcing_nstep M x v hx hv S
    have hwnorm : Tendsto (fun t => ‖w t‖) atTop (𝓝 0) := by
      simpa using hw0.norm
    have hsub : ∀ r : Fin S, Tendsto (fun j => ‖x (j * S + (r : ℕ))‖) atTop (𝓝 0) := by
      intro r
      apply tendsto_zero_of_contraction_add_vanishing (q := 1 / 2)
        (a := fun j => ‖x (j * S + (r : ℕ))‖) (e := fun j => ‖w (j * S + (r : ℕ))‖)
      · norm_num
      · norm_num
      · intro j
        exact norm_nonneg _
      · intro j
        exact norm_nonneg _
      · intro j
        have hidx : (j + 1) * S + (r : ℕ) = (j * S + (r : ℕ)) + S := by ring
        have hde := hwdecomp (j * S + (r : ℕ))
        calc ‖x ((j + 1) * S + (r : ℕ))‖ = ‖x ((j * S + (r : ℕ)) + S)‖ := by rw [hidx]
          _ = ‖(M ^ S).mulVec (x (j * S + (r : ℕ))) + w (j * S + (r : ℕ))‖ := by
            rw [hde]
          _ ≤ ‖(M ^ S).mulVec (x (j * S + (r : ℕ)))‖ + ‖w (j * S + (r : ℕ))‖ :=
            norm_add_le _ _
          _ ≤ 1 / 2 * ‖x (j * S + (r : ℕ))‖ + ‖w (j * S + (r : ℕ))‖ :=
            add_le_add (hcontr _) le_rfl
      · have hinner : Tendsto (fun j : ℕ => j * S + (r : ℕ)) atTop atTop := by
          apply tendsto_atTop_mono (fun j => ?_) tendsto_id
          calc j = j * 1 := (mul_one j).symm
            _ ≤ j * S := Nat.mul_le_mul_left j hSpos
            _ ≤ j * S + (r : ℕ) := Nat.le_add_right _ _
        exact hwnorm.comp hinner
    have hxnorm : Tendsto (fun k => ‖x k‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      choose J hJ using fun r : Fin S => Metric.tendsto_atTop.mp (hsub r) ε hε
      refine ⟨(Finset.univ.sup J) * S + S, fun k hk => ?_⟩
      have hr : k % S < S := Nat.mod_lt k hSpos
      have hq : J ⟨k % S, hr⟩ ≤ k / S := by
        refine le_trans (Finset.le_sup (Finset.mem_univ _)) ?_
        rw [Nat.le_div_iff_mul_le hSpos]
        calc Finset.univ.sup J * S ≤ Finset.univ.sup J * S + S := Nat.le_add_right _ _
          _ ≤ k := hk
      have hkk : k / S * S + k % S = k := by
        have h := Nat.div_add_mod k S
        rw [mul_comm S (k / S)] at h
        exact h
      have hJ' := hJ ⟨k % S, hr⟩ (k / S) hq
      have hcoe : ((⟨k % S, hr⟩ : Fin S) : ℕ) = k % S := rfl
      rw [hcoe, hkk] at hJ'
      exact hJ'
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hxnorm
  · exact tendsto_pi_nhds.mpr fun i => ((not_nonempty_iff.mp hne).false i).elim

private theorem tendsto_zero_of_sq_tendsto_zero {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hf : Tendsto (fun k => f k ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  simpa [Real.sqrt_sq (hf0 _), Real.sqrt_zero] using hf.sqrt

private theorem coercive_of_posDef {m : Type*} [Fintype m]
    (R : Matrix m m ℝ) (hR : R.PosDef) (hm : Nonempty m) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : m → ℝ, c * ‖z‖ ^ 2 ≤ z ⬝ᵥ (R.mulVec z) := by
  have hQcont : Continuous (fun z : m → ℝ => z ⬝ᵥ (R.mulVec z)) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hS : IsCompact (Metric.sphere (0 : m → ℝ) 1) :=
    isCompact_sphere (0 : m → ℝ) 1
  have hSne : (Metric.sphere (0 : m → ℝ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨z₀, hz₀mem, hz₀min⟩ := hS.exists_isMinOn hSne hQcont.continuousOn
  rw [mem_sphere_zero_iff_norm] at hz₀mem
  have hz₀ne : z₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz₀mem
    exact zero_ne_one hz₀mem
  have hc : 0 < z₀ ⬝ᵥ (R.mulVec z₀) := by
    simpa using hR.dotProduct_mulVec_pos hz₀ne
  refine ⟨z₀ ⬝ᵥ (R.mulVec z₀), hc, fun z => ?_⟩
  by_cases hz : z = 0
  · subst hz
    rw [norm_zero, Matrix.mulVec_zero, zero_dotProduct]
    simp
  · have htpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hzunit : ‖(‖z‖⁻¹ • z)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr htpos.le),
        inv_mul_cancel₀ (ne_of_gt htpos)]
    have hmem : (‖z‖⁻¹ • z) ∈ Metric.sphere (0 : m → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact hzunit
    have hle : z₀ ⬝ᵥ (R.mulVec z₀) ≤ (‖z‖⁻¹ • z) ⬝ᵥ (R.mulVec (‖z‖⁻¹ • z)) :=
      isMinOn_iff.mp hz₀min _ hmem
    have hscale : z ⬝ᵥ (R.mulVec z)
        = ‖z‖ ^ 2 * ((‖z‖⁻¹ • z) ⬝ᵥ (R.mulVec (‖z‖⁻¹ • z))) := by
      have hz_eq : z = ‖z‖ • (‖z‖⁻¹ • z) := by
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt htpos), one_smul]
      conv_lhs => rw [hz_eq]
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    calc (z₀ ⬝ᵥ (R.mulVec z₀)) * ‖z‖ ^ 2
        ≤ ((‖z‖⁻¹ • z) ⬝ᵥ (R.mulVec (‖z‖⁻¹ • z))) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = z ⬝ᵥ (R.mulVec z) := by rw [hscale]; ring

-- The frozen statement names the binder `hR` but the rest of its type never uses it,
-- so the unused-variables linter flags it; this option silences only that.
set_option linter.unusedVariables false in
/-- **Vanishing forcing of a stable system, and finite cost under detectability.**
In discrete time, if a complex square matrix `M` has powers tending to zero and
`x(k+1) = M x(k) + v(k)` with `v(k) → 0`, then `x(k) → 0` for every initial state.
For real matrices `A ∈ ℝ^{n×n}`, `B ∈ ℝ^{n×m}`, `C ∈ ℝ^{q×n}` and positive definite
`R ∈ ℝ^{m×m}`, assume some `L` makes the powers of `A + LC` tend to zero. If
`x(k+1) = A x(k) + B u(k)` and the series with terms `‖C x(k)‖² + u(k)ᵀ R u(k)`
is summable, then `x(k) → 0`.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf),
2nd ed. (1998), §7.3, Lemma 7.3.2 and Proposition 7.3.3 (p. 328) give the decaying-input
result for the zero-state response. Proposition C.5.1(2) and Definition C.5.2 (pp. 491–492)
give the equivalent power-decay and spectral criteria. The proof of Lemma 7.3.4 (p. 329)
uses an observer with zero control; it does not prove the finite-cost implication for
arbitrary controls stated here. -/
public theorem tendsto_zero_of_vanishing_forcing_and_detectable_finite_cost :
    (∀ {n : Type*} [Fintype n] [DecidableEq n]
      (M : Matrix n n ℂ) (x v : ℕ → n → ℂ),
      Tendsto (fun k : ℕ => M ^ k) atTop (𝓝 0) →
      (∀ k, x (k + 1) = M.mulVec (x k) + v k) →
      Tendsto v atTop (𝓝 0) →
      Tendsto x atTop (𝓝 0)) ∧
    (∀ {n m q : Type*} [Fintype n] [Fintype m] [Fintype q]
      [DecidableEq n] [DecidableEq m] [DecidableEq q]
      (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
      (R : Matrix m m ℝ) (hR : R.PosDef)
      (x : ℕ → n → ℝ) (u : ℕ → m → ℝ),
      (∃ L : Matrix n q ℝ, Tendsto (fun k : ℕ => (A + L * C) ^ k) atTop (𝓝 0)) →
      (∀ k, x (k + 1) = A.mulVec (x k) + B.mulVec (u k)) →
      Summable (fun k => ‖C.mulVec (x k)‖ ^ 2 + (u k) ⬝ᵥ (R.mulVec (u k))) →
      Tendsto x atTop (𝓝 0)) := by
  constructor
  · intro n _ _ M x v hM hx hv
    exact tendsto_zero_of_vanishing_forcing M x v hM hx hv
  · intro n m q _ _ _ _ _ _ A B C R hR x u hL hx hcost
    obtain ⟨L, hLconv⟩ := hL
    have hcost0 : Tendsto (fun k => ‖C.mulVec (x k)‖ ^ 2 + (u k) ⬝ᵥ (R.mulVec (u k)))
        atTop (𝓝 0) := hcost.tendsto_atTop_zero
    have hbnn : ∀ k, 0 ≤ (u k) ⬝ᵥ (R.mulVec (u k)) := by
      intro k
      by_cases hk : u k = 0
      · rw [hk]
        simp
      · have h := hR.dotProduct_mulVec_pos hk
        simpa using le_of_lt h
    have ha0 : Tendsto (fun k => ‖C.mulVec (x k)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun k => sq_nonneg _)
        (fun k => le_add_of_nonneg_right (hbnn k)) hcost0
    have hb0 : Tendsto (fun k => (u k) ⬝ᵥ (R.mulVec (u k))) atTop (𝓝 0) :=
      squeeze_zero (fun k => hbnn k)
        (fun k => le_add_of_nonneg_left (sq_nonneg _)) hcost0
    have hCxnorm : Tendsto (fun k => ‖C.mulVec (x k)‖) atTop (𝓝 0) :=
      tendsto_zero_of_sq_tendsto_zero (fun k => norm_nonneg _) ha0
    have hCx0 : Tendsto (fun k => C.mulVec (x k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hCxnorm
    have hu0 : Tendsto u atTop (𝓝 0) := by
      by_cases hm : Nonempty m
      · obtain ⟨c, hcpos, hcoer⟩ := coercive_of_posDef R hR hm
        have hginv : Tendsto (fun k => c⁻¹ * ((u k) ⬝ᵥ (R.mulVec (u k)))) atTop (𝓝 0) := by
          have hbase : Tendsto (fun _ : ℕ => c⁻¹) atTop (𝓝 c⁻¹) := tendsto_const_nhds
          simpa using hbase.mul hb0
        have hnormsq : Tendsto (fun k => ‖u k‖ ^ 2) atTop (𝓝 0) := by
          apply squeeze_zero (fun k => sq_nonneg _) _ hginv
          intro k
          have h1 := hcoer (u k)
          have hcne : c ≠ 0 := ne_of_gt hcpos
          have h2 : ‖u k‖ ^ 2 = c⁻¹ * (c * ‖u k‖ ^ 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
          rw [h2]
          exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcpos.le)
        have hunorm : Tendsto (fun k => ‖u k‖) atTop (𝓝 0) :=
          tendsto_zero_of_sq_tendsto_zero (fun k => norm_nonneg _) hnormsq
        exact tendsto_zero_iff_norm_tendsto_zero.mpr hunorm
      · exact tendsto_pi_nhds.mpr fun i => ((not_nonempty_iff.mp hm).false i).elim
    have hBu : Tendsto (fun k => B.mulVec (u k)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((continuous_const.matrix_mulVec continuous_id).tendsto 0).comp hu0
    have hLCx : Tendsto (fun k => L.mulVec (C.mulVec (x k))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((continuous_const.matrix_mulVec continuous_id).tendsto 0).comp hCx0
    have hw0 : Tendsto (fun k => B.mulVec (u k) - L.mulVec (C.mulVec (x k)))
        atTop (𝓝 0) := by
      simpa using hBu.sub hLCx
    have hx' : ∀ k, x (k + 1) = (A + L * C).mulVec (x k)
        + (B.mulVec (u k) - L.mulVec (C.mulVec (x k))) := by
      intro k
      have hAC : (A + L * C).mulVec (x k)
          = A.mulVec (x k) + L.mulVec (C.mulVec (x k)) := by
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      rw [hx, hAC]
      abel
    exact tendsto_zero_of_vanishing_forcing (A + L * C) x
      (fun k => B.mulVec (u k) - L.mulVec (C.mulVec (x k))) hLconv hx' hw0

end MathlibExt.Analysis.Control.VanishingForcingWanted
