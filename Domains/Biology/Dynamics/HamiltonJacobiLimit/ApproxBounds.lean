/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Approx

/-!
# One-state bounds on the log-count generator by Riemann sums

Draft. Under a vertex comparison with slope `q` on a window `|y| ≤ R`, the log-count generator at
a vertex is at most `b - d + e^{2 c θ + η} P⁺ RS(R + 1) + p̄ · 2 e^{L'} ∫ tail + Eb`, and at least
`b - d + e^{-2 c θ - η} P⁻ RS(R) - Eb`, where `RS` are Riemann sums of `G e^{q ·}`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology MeasureTheory

namespace ApproxBounds

variable {m : ℕ+}

/-- The Riemann sum of `G e^{q ·}` over the window `[-R, R)` at step `h`. -/
noncomputable def RS (G : ℝ → ℝ) (q h R : ℝ) : ℝ :=
  ∑ ℓ' ∈ RiemannConv.window h R, h * (G (h * ℓ') * Real.exp (q * (h * ℓ')))

/-- **Upper one-state bound.** -/
theorem Lf_le {K : ℕ} (hK : 1 < K) {b d p : Trait → ℝ} {G : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x) (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y)
    {bbar dbar pbar N₀ L' CR R₀ R q η θ P : ℝ} (hbb : ∀ x, b x ≤ bbar) (hdb : ∀ x, d x ≤ dbar)
    (hpb : ∀ x, p x ≤ pbar) (hN0 : 0 < N₀) (hR₀ : 0 ≤ R₀) (hL' : 0 ≤ L')
    (hGr : AntitoneOn G (Ici R₀)) (hGl : MonotoneOn G (Iic (-R₀)))
    (hint : Integrable fun y => G y * Real.exp (L' * |y|)) (hR : R₀ + 1 ≤ R)
    (hh1 : spacing m * Real.log K ≤ 1)
    (hCR : ∑ ℓ, Slopes.wt K m G ℓ * Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|)) ≤ CR)
    (n : Population m) (hn : ∀ j, 2 ≤ n j) (hN : ∀ j, N₀ ≤ n j)
    (hLip : ∀ j ℓ, exponent K (n (j + ℓ)) - exponent K (n j) ≤ L' * |Grid.rep (trait m ℓ)|)
    (Â : Fin (m : ℕ) → ℝ) (hθ : ∀ j, |exponent K (n j) - Â j| ≤ θ) (v : Fin (m : ℕ))
    (hcmp : ∀ ℓ, |MutSplit.ycoord K m ℓ| ≤ R →
      Real.log K * (Â (v + ℓ) - Â v) ≤ q * MutSplit.ycoord K m ℓ + η)
    (hP : ∀ ℓ, |MutSplit.ycoord K m ℓ| ≤ R → p (trait m (v + ℓ)) ≤ P) (hP0 : 0 ≤ P) :
    LogCount.Lf K m b d p G n v ≤ b (trait m v) - d (trait m v) +
      Real.exp (2 * Real.log K * θ + η) * (P * RS G q (spacing m * Real.log K) (R + 1)) +
      pbar * (2 * Real.exp L' * ∫ y, TailSum.tailF G L' R y) +
      (bbar + 2 * dbar + pbar * CR) / N₀ := by
  have hn0 : ∀ j, n j ≠ 0 := fun j => by have := hn j; omega
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hpbar : 0 ≤ pbar := (hp 0).trans (hpb 0)
  have hS := MutSplit.mutSum_le_split hK hp hG0 hpb n hn0 hLip Â hθ v hcmp
  have hW := WindowSum.le_riemann hK hG0 (R := R) (q := q) hP0 (fun ℓ => p (trait m (v + ℓ))) hP
  have hT := TailSum.tail_le hK hG0 hR₀ hL' hGr hGl hint hR hh1 (m := m)
  have hSle := Slopes.mutSum_le hK hp hG0 hpb n hn0 hLip hCR v
  have habs := (abs_le.1 (LogCount.abs_Lf_sub_le K hb hd hp hG0 hK.le n v (hn v))).2
  have hS0 : 0 ≤ LogCount.mutSum K m p G n v := by
    rw [LogCount.mutSum_eq hK p G n hn0 v]
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (mul_nonneg (Slopes.wt_nonneg hK.le hG0 ℓ)
      (hp _)) (Real.exp_pos _).le
  have hEb : (b (trait m v) + 2 * d (trait m v) + LogCount.mutSum K m p G n v) / n v ≤
      (bbar + 2 * dbar + pbar * CR) / N₀ := by
    have hnum : b (trait m v) + 2 * d (trait m v) + LogCount.mutSum K m p G n v ≤
        bbar + 2 * dbar + pbar * CR := by linarith [hbb (trait m v), hdb (trait m v)]
    have hnum0 : 0 ≤ b (trait m v) + 2 * d (trait m v) + LogCount.mutSum K m p G n v := by
      linarith [hb (trait m v), hd (trait m v)]
    calc (b (trait m v) + 2 * d (trait m v) + LogCount.mutSum K m p G n v) / n v
        ≤ (bbar + 2 * dbar + pbar * CR) / n v :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (bbar + 2 * dbar + pbar * CR) / N₀ :=
          div_le_div_of_nonneg_left (hnum0.trans hnum) hN0 (hN v)
  have he := Real.exp_pos (2 * Real.log K * θ + η)
  have h1 := mul_le_mul_of_nonneg_left hW he.le
  have h2 := mul_le_mul_of_nonneg_left hT hpbar
  unfold RS
  linarith

/-- **Lower one-state bound.** -/
theorem Lf_ge {K : ℕ} (hK : 1 < K) {b d p : Trait → ℝ} {G : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x) (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y)
    {bbar dbar pbar N₀ L' CR R q η θ P : ℝ} (hbb : ∀ x, b x ≤ bbar) (hdb : ∀ x, d x ≤ dbar)
    (hpb : ∀ x, p x ≤ pbar) (hN0 : 0 < N₀)
    (hCR : ∑ ℓ, Slopes.wt K m G ℓ * Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|)) ≤ CR)
    (hfit : R < Real.log K / 2)
    (n : Population m) (hn : ∀ j, 2 ≤ n j) (hN : ∀ j, N₀ ≤ n j)
    (hLip : ∀ j ℓ, exponent K (n (j + ℓ)) - exponent K (n j) ≤ L' * |Grid.rep (trait m ℓ)|)
    (Â : Fin (m : ℕ) → ℝ) (hθ : ∀ j, |exponent K (n j) - Â j| ≤ θ) (v : Fin (m : ℕ))
    (hcmp : ∀ ℓ, |MutSplit.ycoord K m ℓ| ≤ R →
      q * MutSplit.ycoord K m ℓ - η ≤ Real.log K * (Â (v + ℓ) - Â v))
    (hP : ∀ ℓ, |MutSplit.ycoord K m ℓ| ≤ R → P ≤ p (trait m (v + ℓ))) :
    b (trait m v) - d (trait m v) +
      Real.exp (-(2 * Real.log K * θ) - η) * (P * RS G q (spacing m * Real.log K) R) -
      (bbar + 2 * dbar + pbar * CR) / N₀ ≤ LogCount.Lf K m b d p G n v := by
  have hn0 : ∀ j, n j ≠ 0 := fun j => by have := hn j; omega
  have hS := MutSplit.mutSum_ge_split hK hp hG0 n hn0 Â hθ v hcmp (G := G)
  have hW := WindowSum.ge_riemann hK hG0 (R := R) (q := q) (A := P)
    (fun ℓ => p (trait m (v + ℓ))) (fun ℓ => hp _) hP hfit
  have hSle := Slopes.mutSum_le hK hp hG0 hpb n hn0 hLip hCR v
  have habs := (abs_le.1 (LogCount.abs_Lf_sub_le K hb hd hp hG0 hK.le n v (hn v))).1
  have hS0 : 0 ≤ LogCount.mutSum K m p G n v := by
    rw [LogCount.mutSum_eq hK p G n hn0 v]
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (mul_nonneg (Slopes.wt_nonneg hK.le hG0 ℓ)
      (hp _)) (Real.exp_pos _).le
  have hEb : (b (trait m v) + 2 * d (trait m v) + LogCount.mutSum K m p G n v) / n v ≤
      (bbar + 2 * dbar + pbar * CR) / N₀ := by
    have hnum : b (trait m v) + 2 * d (trait m v) + LogCount.mutSum K m p G n v ≤
        bbar + 2 * dbar + pbar * CR := by linarith [hbb (trait m v), hdb (trait m v)]
    have hnum0 : 0 ≤ b (trait m v) + 2 * d (trait m v) + LogCount.mutSum K m p G n v := by
      linarith [hb (trait m v), hd (trait m v)]
    calc (b (trait m v) + 2 * d (trait m v) + LogCount.mutSum K m p G n v) / n v
        ≤ (bbar + 2 * dbar + pbar * CR) / n v :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (bbar + 2 * dbar + pbar * CR) / N₀ :=
          div_le_div_of_nonneg_left (hnum0.trans hnum) hN0 (hN v)
  have he := Real.exp_pos (-(2 * Real.log K * θ) - η)
  have h1 := mul_le_mul_of_nonneg_left hW he.le
  unfold RS
  linarith

/-- **Riemann sums converge.** -/
theorem tendsto_RS {G : ℝ → ℝ} (hGc : Continuous G) (q : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {h : ℕ → ℝ} (hpos : ∀ j, 0 < h j) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun j => RS G q (h j) R) atTop
      (𝓝 (∫ y in (-R)..R, G y * Real.exp (q * y))) := by
  set F : ℝ → ℝ := fun y => G y * Real.exp (q * y)
  have hFc : Continuous F := hGc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hK : IsCompact (Icc (-R) (R + 1)) := isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hFc.continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hFc.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / (4 * (2 * R + 2))
  have hε' : 0 < ε' := by positivity
  obtain ⟨η, hη, hηF⟩ := Metric.uniformContinuousOn_iff.1 huc ε' hε'
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (-R) ⟨le_rfl, by linarith⟩)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hh (min (min η 1) (ε / (4 * (C + 1)))) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have hjN := hN j hj
  rw [Real.dist_eq, sub_zero, abs_of_pos (hpos j)] at hjN
  have h1 : h j < η := lt_of_lt_of_le hjN ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : h j < 1 := lt_of_lt_of_le hjN ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : h j < ε / (4 * (C + 1)) := lt_of_lt_of_le hjN (min_le_right _ _)
  have hb := RiemannConv.abs_sum_sub_integral_le hFc (hpos j) hR (ε := ε') (C := C)
    (fun y y' hy hy' hyy => by
      have := hηF y ⟨hy.1, by linarith [hy.2]⟩ y' ⟨hy'.1, by linarith [hy'.2]⟩
        (by rw [Real.dist_eq]; linarith)
      rw [Real.dist_eq] at this; exact this.le)
    (fun y hy => by
      have := hC y ⟨hy.1, by linarith [hy.2]⟩; rwa [Real.norm_eq_abs] at this)
  rw [Real.dist_eq]
  unfold RS
  refine lt_of_le_of_lt hb ?_
  have e1 : (2 * R + h j) * ε' ≤ ε / 4 := by
    have : (2 * R + h j) ≤ 2 * R + 2 := by linarith
    calc (2 * R + h j) * ε' ≤ (2 * R + 2) * ε' := mul_le_mul_of_nonneg_right this hε'.le
      _ = ε / 4 := by simp only [ε']; field_simp
  have e2 : 2 * h j * C ≤ ε / 2 := by
    have : h j * (C + 1) < ε / 4 := by
      rw [lt_div_iff₀ (by positivity)] at h3; nlinarith
    nlinarith [(hpos j).le]
  linarith

end ApproxBounds

end WantedExt.Biology.HamiltonJacobiLimitWanted
