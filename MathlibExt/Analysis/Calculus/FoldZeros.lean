/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.IntermediateValue

/-!
# The fold of the zeros of a one-parameter family

Let `F₀, B : ℝ → ℝ` be `C²`, and let `c` be a double zero of `F₀`: `F₀ c = 0`, `F₀'(c) = 0` and
`F₀''(c) ≠ 0`, with `B c ≠ 0`. Near `c`, the zeros of the family `F₀ - μ B` undergo a fold
(saddle-node) as `μ` crosses `0`: two simple zeros, one on each side of `c` and with derivatives
of opposite signs, for `μ F₀''(c) B(c) > 0`, the double zero `c` alone at `μ = 0`, and none for
`μ F₀''(c) B(c) < 0`. For the equation `ẋ = F₀(x) - μ B(x)` these are the equilibria of the
one-dimensional saddle-node bifurcation (Kuznetsov, section "One-dimensional Case"), whose normal
form `ẏ = β + σ y²`, with `σ = ±1` the sign of the second derivative in `x` at the bifurcation
point, has two equilibria, one stable and one unstable, for `σ β < 0` and none for `σ β > 0`.

## Main results

* `saddle_node_zeros`: the fold, on an interval `(c - δ, c + δ)` and for `0 < |μ| < η`.

## Implementation notes

On the interval, `B ≠ 0`, and the zeros of `F₀ - μ B` are the solutions of `F₀ / B = μ`. The
derivative of `F₀ / B` has the sign of `(F₀' B - F₀ B') B` and that of `c - x` near `c` when
`F₀''(c) B(c) < 0`, so `F₀ / B` increases to its value `0` at `c` and then decreases. The case
`F₀''(c) B(c) > 0` follows by replacing `F₀` with `-F₀`. The form of the statement, for `C²`
functions on an explicit interval, and the proofs are derived here.

## References

* Yu. A. Kuznetsov, *Saddle-node bifurcation*, Scholarpedia 1(10):1859 (2006),
  doi:10.4249/scholarpedia.1859, section "One-dimensional Case".
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Analysis.Calculus.FoldZeros

-- Proof-only: let `G` be differentiable near `c`, with `sign (G' x) = sign (c - x)` for `x` near
-- `c`. For every `δ₀ > 0` there are `δ ∈ (0, δ₀]` and `η > 0` such that, on `(c - δ, c + δ)`,
-- `G` takes each value in `(G c - η, G c)` exactly twice, once on each side of `c`, takes `G c`
-- only at `c` and takes no value in `(G c, G c + η)`, and `G' > 0` on `(c - δ, c)` and `G' < 0`
-- on `(c, c + δ)`.
private theorem fold_max {G : ℝ → ℝ} {c δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hdiff : ∀ᶠ x in 𝓝 c, DifferentiableAt ℝ G x)
    (hsign : ∀ᶠ x in 𝓝 c, SignType.sign (deriv G x) = SignType.sign (c - x)) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ η > 0,
      (∀ μ ∈ Ioo (G c - η) (G c), ∃ a ∈ Ioo (c - δ) c, ∃ b ∈ Ioo c (c + δ),
        {x ∈ Ioo (c - δ) (c + δ) | G x = μ} = {a, b}) ∧
      {x ∈ Ioo (c - δ) (c + δ) | G x = G c} = {c} ∧
      (∀ μ ∈ Ioo (G c) (G c + η), {x ∈ Ioo (c - δ) (c + δ) | G x = μ} = ∅) ∧
      (∀ x ∈ Ioo (c - δ) c, 0 < deriv G x) ∧ ∀ x ∈ Ioo c (c + δ), deriv G x < 0 := by
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.1 (hdiff.and hsign)
  set δ := min δ₀ (δ₁ / 2) with hδdef
  have hδpos : 0 < δ := lt_min hδ₀ (by positivity)
  have hδle : δ ≤ δ₁ / 2 := min_le_right _ _
  have hin : ∀ x ∈ Icc (c - δ) (c + δ), dist x c < δ₁ := fun x hx => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hdG : ∀ x ∈ Icc (c - δ) (c + δ), DifferentiableAt ℝ G x := fun x hx => (hδ₁' (hin x hx)).1
  have hcont : ContinuousOn G (Icc (c - δ) (c + δ)) :=
    fun x hx => (hdG x hx).continuousAt.continuousWithinAt
  have hleft : ∀ x ∈ Ioo (c - δ) c, 0 < deriv G x := fun x hx => by
    have := (hδ₁' (hin x ⟨hx.1.le, by linarith [hx.2]⟩)).2
    rwa [sign_pos (sub_pos.2 hx.2), sign_eq_one_iff] at this
  have hright : ∀ x ∈ Ioo c (c + δ), deriv G x < 0 := fun x hx => by
    have := (hδ₁' (hin x ⟨by linarith [hx.1], hx.2.le⟩)).2
    rwa [sign_neg (sub_neg.2 hx.1), sign_eq_neg_one_iff] at this
  have hmono : StrictMonoOn G (Icc (c - δ) c) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hcont.mono (Icc_subset_Icc le_rfl (by linarith))) fun x hx => by
        rw [interior_Icc] at hx; exact hleft x hx
  have hanti : StrictAntiOn G (Icc c (c + δ)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)) fun x hx => by
        rw [interior_Icc] at hx; exact hright x hx
  have hlo : G (c - δ) < G c := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hhi : G (c + δ) < G c := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  -- `G ≤ G c` on the interval, with equality only at `c`.
  have hle : ∀ x ∈ Ioo (c - δ) (c + δ), G x ≤ G c ∧ (x ≠ c → G x < G c) := fun x hx => by
    rcases lt_trichotomy x c with h | h | h
    · have := hmono ⟨hx.1.le, h.le⟩ ⟨by linarith, le_rfl⟩ h
      exact ⟨this.le, fun _ => this⟩
    · exact ⟨h ▸ le_rfl, fun h' => absurd h h'⟩
    · have := hanti ⟨le_rfl, by linarith⟩ ⟨h.le, hx.2.le⟩ h
      exact ⟨this.le, fun _ => this⟩
  set η := G c - max (G (c - δ)) (G (c + δ)) with hη
  have hηpos : 0 < η := by rw [hη, sub_pos]; exact max_lt hlo hhi
  refine ⟨δ, hδpos, min_le_left _ _, η, hηpos, fun μ hμ => ?_, ?_, fun μ hμ => ?_, hleft, hright⟩
  · have hμlo : G (c - δ) < μ := by linarith [hμ.1, le_max_left (G (c - δ)) (G (c + δ))]
    have hμhi : G (c + δ) < μ := by linarith [hμ.1, le_max_right (G (c - δ)) (G (c + δ))]
    obtain ⟨a, ha, haμ⟩ := intermediate_value_Ioo (by linarith)
      (hcont.mono (Icc_subset_Icc le_rfl (by linarith))) ⟨hμlo, hμ.2⟩
    obtain ⟨b, hb, hbμ⟩ := intermediate_value_Ioo' (by linarith)
      (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)) ⟨hμhi, hμ.2⟩
    refine ⟨a, ha, b, hb, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · rcases lt_trichotomy x c with h | h | h
      · exact Or.inl (hmono.injOn ⟨hx.1.1.le, h.le⟩ ⟨ha.1.le, ha.2.le⟩ (hx.2.trans haμ.symm))
      · rw [h] at hx; exact absurd hx.2 (ne_of_gt hμ.2)
      · exact Or.inr (hanti.injOn ⟨h.le, hx.1.2.le⟩ ⟨hb.1.le, hb.2.le⟩ (hx.2.trans hbμ.symm))
    · rcases hx with h | h
      · rw [h]; exact ⟨⟨ha.1, by linarith [ha.2]⟩, haμ⟩
      · rw [h]; exact ⟨⟨by linarith [hb.1], hb.2⟩, hbμ⟩
  · refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · by_contra hne
      exact absurd hx.2 ((hle x hx.1).2 hne).ne
    · rw [hx]; exact ⟨⟨by linarith, by linarith⟩, rfl⟩
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have := (hle x hx.1).1
    rw [hx.2] at this
    linarith [hμ.1]


-- Proof-only: let `F₀` and `B` be `C²` with `F₀ c = 0`, `F₀'(c) = 0` and `F₀''(c) B(c) < 0`. For
-- every `δ₀ > 0` there are `δ ∈ (0, δ₀]` and `η > 0` such that `c` is the only zero of `F₀` in
-- `(c - δ, c + δ)` and, for `0 < |μ| < η`, `F₀ - μ B` has there exactly two zeros, one on each
-- side of `c` and with derivatives of opposite signs, when `μ F₀''(c) B(c) > 0`, and none when
-- `μ F₀''(c) B(c) < 0`.
private theorem saddleNode_neg {F₀ B : ℝ → ℝ} {c δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hF : ContDiff ℝ 2 F₀)
    (hB : ContDiff ℝ 2 B) (h0 : F₀ c = 0) (h1 : deriv F₀ c = 0)
    (hK : deriv (deriv F₀) c * B c < 0) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ η > 0, {x ∈ Ioo (c - δ) (c + δ) | F₀ x = 0} = {c} ∧
      ∀ μ, |μ| < η → μ ≠ 0 →
        (0 < μ * (deriv (deriv F₀) c * B c) → ∃ a ∈ Ioo (c - δ) c, ∃ b ∈ Ioo c (c + δ),
          {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} = {a, b} ∧
          deriv (fun y => F₀ y - μ * B y) a * deriv (fun y => F₀ y - μ * B y) b < 0) ∧
        (μ * (deriv (deriv F₀) c * B c) < 0 →
          {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} = ∅) := by
  have hBc : B c ≠ 0 := fun h => by rw [h, mul_zero] at hK; exact lt_irrefl _ hK
  have hC2F : ContDiff ℝ (1 + 1) F₀ := hF
  have hC2B : ContDiff ℝ (1 + 1) B := hB
  have hFd := hF.differentiable two_ne_zero
  have hBd := hB.differentiable two_ne_zero
  have hF'd : Differentiable ℝ (deriv F₀) := hC2F.deriv'.differentiable one_ne_zero
  have hB'd : Differentiable ℝ (deriv B) := hC2B.deriv'.differentiable one_ne_zero
  -- `B` keeps the sign of `B c` near `c`.
  have hBev : ∀ᶠ x in 𝓝 c, 0 < B x * B c := by
    have : Tendsto (fun x => B x * B c) (𝓝 c) (𝓝 (B c * B c)) :=
      (hB.continuous.continuousAt.tendsto).mul_const (B c)
    exact this.eventually (lt_mem_nhds (mul_self_pos.2 hBc))
  obtain ⟨δB, hδB, hδB'⟩ := Metric.eventually_nhds_iff.1 hBev
  -- `N = F₀' B - F₀ B'` has a simple zero at `c`, with derivative `F₀''(c) B(c)`.
  set N : ℝ → ℝ := fun x => deriv F₀ x * B x - F₀ x * deriv B x with hN
  have hNder : HasDerivAt N (deriv (deriv F₀) c * B c) c := by
    have := ((hF'd c).hasDerivAt.mul (hBd c).hasDerivAt).sub
      ((hFd c).hasDerivAt.mul (hB'd c).hasDerivAt)
    convert this using 1
    rw [h0, h1]; ring
  have hN0 : N c = 0 := by simp only [hN, h0, h1]; ring
  have hNsign : ∀ᶠ x in 𝓝 c, SignType.sign (N x) = SignType.sign (c - x) :=
    eventually_nhdsWithin_sign_eq_of_deriv_neg (by rw [hNder.deriv]; exact hK) hN0
  -- `G = F₀ / B` has derivative `N / B²` where `B ≠ 0`.
  set G : ℝ → ℝ := fun x => F₀ x / B x with hG
  have hGder : ∀ x, B x ≠ 0 → HasDerivAt G (N x / B x ^ 2) x := fun x hx =>
    (hFd x).hasDerivAt.div (hBd x).hasDerivAt hx
  have hBne : ∀ᶠ x in 𝓝 c, B x ≠ 0 := hBev.mono fun x hx h => by rw [h, zero_mul] at hx; linarith
  have hdiff : ∀ᶠ x in 𝓝 c, DifferentiableAt ℝ G x :=
    hBne.mono fun x hx => (hGder x hx).differentiableAt
  have hsign : ∀ᶠ x in 𝓝 c, SignType.sign (deriv G x) = SignType.sign (c - x) := by
    filter_upwards [hBne, hNsign] with x hx hx'
    rw [(hGder x hx).deriv, ← hx']
    have hpow : 0 < B x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx))
    rcases lt_trichotomy (N x) 0 with h | h | h
    · rw [sign_neg h, sign_neg (div_neg_of_neg_of_pos h hpow)]
    · rw [h, zero_div]
    · rw [sign_pos h, sign_pos (div_pos h hpow)]
  obtain ⟨δ, hδ, hδle, η, hη, hpair, hsingle, hnone, hleft, hright⟩ :=
    fold_max (lt_min hδ₀ hδB) hdiff hsign
  have hδle₀ : δ ≤ δ₀ := hδle.trans (min_le_left _ _)
  have hBU : ∀ x ∈ Ioo (c - δ) (c + δ), 0 < B x * B c := fun x hx => hδB' (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hδle.trans (min_le_right δ₀ δB)])
  have hBU' : ∀ x ∈ Ioo (c - δ) (c + δ), B x ≠ 0 := fun x hx h => by
    have := hBU x hx; rw [h, zero_mul] at this; exact lt_irrefl _ this
  have hGc : G c = 0 := by simp only [hG, h0, zero_div]
  -- On the interval, the zeros of `F₀ - μ B` are the solutions of `G = μ`.
  have hzero : ∀ μ, {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} =
      {x ∈ Ioo (c - δ) (c + δ) | G x = μ} := fun μ => Set.ext fun x => by
    refine ⟨fun hx => ⟨hx.1, ?_⟩, fun hx => ⟨hx.1, ?_⟩⟩
    · simp only [hG]; rw [div_eq_iff (hBU' x hx.1)]; linarith [hx.2]
    · have := hx.2; simp only [hG] at this; rw [div_eq_iff (hBU' x hx.1)] at this; linarith
  -- At a zero of `F₀ - μ B`, the derivative times `B` is `N`.
  have hderN : ∀ μ x, F₀ x - μ * B x = 0 →
      deriv (fun y => F₀ y - μ * B y) x * B x = N x := fun μ x hx => by
    have hh : HasDerivAt (fun y => F₀ y - μ * B y) (deriv F₀ x - μ * deriv B x) x :=
      (hFd x).hasDerivAt.sub ((hBd x).hasDerivAt.const_mul μ)
    rw [hh.deriv]
    simp only [hN]
    have : F₀ x = μ * B x := by linarith
    rw [this]; ring
  have hNleft : ∀ x ∈ Ioo (c - δ) c, 0 < N x := fun x hx => by
    have h := hleft x hx
    rw [(hGder x (hBU' x ⟨hx.1, by linarith [hx.2]⟩)).deriv] at h
    have hpow : 0 < B x ^ 2 := by
      have := hBU' x ⟨hx.1, by linarith [hx.2]⟩
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 this))
    by_contra hc
    push Not at hc
    exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hc hpow.le))
  have hNright : ∀ x ∈ Ioo c (c + δ), N x < 0 := fun x hx => by
    have h := hright x hx
    rw [(hGder x (hBU' x ⟨by linarith [hx.1], hx.2⟩)).deriv] at h
    have hpow : 0 < B x ^ 2 := by
      have := hBU' x ⟨by linarith [hx.1], hx.2⟩
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 this))
    by_contra hc
    push Not at hc
    exact absurd h (not_lt.2 (div_nonneg hc hpow.le))
  refine ⟨δ, hδ, hδle₀, η, hη, ?_, fun μ hμ hμ0 => ⟨fun hpos => ?_, fun hneg => ?_⟩⟩
  · have h := hzero 0
    simp only [zero_mul, sub_zero] at h
    rw [h]
    exact hGc ▸ hsingle
  · -- `μ < 0`: two zeros.
    have hμneg : μ < 0 := by
      by_contra h; push Not at h; nlinarith
    have hμmem : μ ∈ Ioo (G c - η) (G c) := by
      rw [hGc]; constructor <;> [linarith [neg_abs_le μ]; exact hμneg]
    obtain ⟨a, ha, b, hb, hab⟩ := hpair μ hμmem
    refine ⟨a, ha, b, hb, by rw [hzero, hab], ?_⟩
    have haz : F₀ a - μ * B a = 0 := by
      have : a ∈ {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} := by
        rw [hzero, hab]; exact Or.inl rfl
      exact this.2
    have hbz : F₀ b - μ * B b = 0 := by
      have : b ∈ {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} := by
        rw [hzero, hab]; exact Or.inr rfl
      exact this.2
    have hNa := hNleft a ha
    have hNb := hNright b hb
    have hBa := hBU a ⟨ha.1, by linarith [ha.2]⟩
    have hBb := hBU b ⟨by linarith [hb.1], hb.2⟩
    have hBab : 0 < B a * B b := by
      have := mul_pos hBa hBb
      have hc2 : 0 < B c * B c := mul_self_pos.2 hBc
      nlinarith
    have hprod := hderN μ a haz
    have hprod' := hderN μ b hbz
    by_contra hcon
    push Not at hcon
    have := mul_nonneg hcon hBab.le
    nlinarith [mul_neg_of_pos_of_neg hNa hNb]
  · -- `μ > 0`: no zero.
    have hμpos : 0 < μ := by
      by_contra h; push Not at h
      have := lt_of_le_of_ne h hμ0
      nlinarith
    rw [hzero]
    exact hnone μ ⟨by rw [hGc]; exact hμpos, by rw [hGc]; linarith [le_abs_self μ]⟩

/-- **Fold of the zeros of a one-parameter family.** Let `F₀, B : ℝ → ℝ` be `C²` with
`F₀ c = 0`, `F₀'(c) = 0`, `F₀''(c) ≠ 0` and `B c ≠ 0`, and let `δ₀ > 0`. There are `δ ∈ (0, δ₀]`
and `η > 0` such that `c` is the only zero of `F₀` in `(c - δ, c + δ)` and, for every `μ` with
`0 < |μ| < η`, the zeros of `F₀ - μ B` in `(c - δ, c + δ)` are: exactly two, `a ∈ (c - δ, c)` and
`b ∈ (c, c + δ)`, at which the derivatives of `F₀ - μ B` have opposite signs, if
`μ F₀''(c) B(c) > 0`; none if `μ F₀''(c) B(c) < 0`.

Kuznetsov's version: for `ẋ = f(x, α)` with `f` smooth, `f(0, 0) = 0`, `f_x(0, 0) = 0`,
`a(0) = f_xx(0, 0) / 2 ≠ 0` and `f_α(0, 0) ≠ 0`, the system is locally topologically equivalent
near the origin to `ẏ = β + σ y²` with `σ = sign a(0) = ±1`, which has two equilibria, one stable
and one unstable, for `σ β < 0` and none for `σ β > 0`.

Source: Yu. A. Kuznetsov, *Saddle-node bifurcation*, Scholarpedia 1(10):1859 (2006), section
"One-dimensional Case". The form here, for `C²` functions `F₀ - μ B` on an explicit interval, and
its proof are derived here. -/
theorem saddle_node_zeros {F₀ B : ℝ → ℝ} {c δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hF : ContDiff ℝ 2 F₀)
    (hB : ContDiff ℝ 2 B) (h0 : F₀ c = 0) (h1 : deriv F₀ c = 0) (h2 : deriv (deriv F₀) c ≠ 0)
    (hBc : B c ≠ 0) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ η > 0, {x ∈ Ioo (c - δ) (c + δ) | F₀ x = 0} = {c} ∧
      ∀ μ, |μ| < η → μ ≠ 0 →
        (0 < μ * (deriv (deriv F₀) c * B c) → ∃ a ∈ Ioo (c - δ) c, ∃ b ∈ Ioo c (c + δ),
          {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} = {a, b} ∧
          deriv (fun y => F₀ y - μ * B y) a * deriv (fun y => F₀ y - μ * B y) b < 0) ∧
        (μ * (deriv (deriv F₀) c * B c) < 0 →
          {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} = ∅) := by
  rcases (mul_ne_zero h2 hBc).lt_or_gt with hK | hK
  · exact saddleNode_neg hδ₀ hF hB h0 h1 hK
  have hd1 : deriv (fun y => -F₀ y) = fun y => -deriv F₀ y := funext fun y => deriv.fun_neg
  have hd2 : deriv (deriv fun y => -F₀ y) c = -deriv (deriv F₀) c := by rw [hd1, deriv.fun_neg]
  obtain ⟨δ, hδ, hδle, η, hη, hsingle, h⟩ :=
    saddleNode_neg (F₀ := fun y => -F₀ y) (c := c) hδ₀ hF.neg hB (by simp [h0])
      (by rw [hd1]; simp [h1]) (by rw [hd2]; linarith)
  have hset : ∀ μ, {x ∈ Ioo (c - δ) (c + δ) | -F₀ x - -μ * B x = 0} =
      {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} := fun μ =>
    Set.ext fun x => and_congr_right fun _ => by constructor <;> intro h <;> linarith
  refine ⟨δ, hδ, hδle, η, hη, ?_, fun μ hμ hμ0 => ⟨fun hpos => ?_, fun hneg => ?_⟩⟩
  · rw [← hsingle]
    exact Set.ext fun x => and_congr_right fun _ => neg_eq_zero.symm
  · obtain ⟨a, ha, b, hb, hab, hprod⟩ := (h (-μ) (by rwa [abs_neg]) (neg_ne_zero.2 hμ0)).1
      (by rw [hd2]; nlinarith)
    refine ⟨a, ha, b, hb, by rw [← hset, hab], ?_⟩
    have heq : (fun y => -F₀ y - -μ * B y) = fun y => -(F₀ y - μ * B y) := funext fun y => by ring
    rw [heq, deriv.fun_neg, deriv.fun_neg] at hprod
    linarith
  · rw [← hset]
    exact (h (-μ) (by rwa [abs_neg]) (neg_ne_zero.2 hμ0)).2 (by rw [hd2]; nlinarith)

end MathlibExt.Analysis.Calculus.FoldZeros
