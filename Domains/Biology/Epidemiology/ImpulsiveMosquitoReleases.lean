/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Set.Function
public import MathlibExt.Analysis.ODE.GronwallIntegral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.ODE.MaximalSolution

/-! # Impulsive limit of short mosquito releases

Solutions of `p' = f(p) + u_ε(t) g(p)`, where `u_ε` releases the dose `cᵢ` at the constant rate
`cᵢ / ε` on `[tᵢ, tᵢ + ε]`, converge pointwise as `ε → 0⁺` to the solution of the impulsive
system: `p' = f(p)` between release times and `p(tᵢ⁺) = G⁻¹(G(p(tᵢ)) + cᵢ)`, with
`G(p) = ∫₀ᵖ dq / g(q)`.

## Proof

* `G` is continuous and strictly increasing on `[0, 1)`, and `G(p) ≥ -log(1 - p) / L` for a
  Lipschitz constant `L` of `g`, since `g(1) = 0`; so `G` maps `[0, 1)` onto `[0, ∞)`.
* The impulsive solution is built from the global solutions of `p' = f(clamp p)` (globally
  Lipschitz), which stay in `[0, 1)` from `[0, 1)`: the field vanishes at `1`, is nonnegative
  at `0`, and a backward Gronwall estimate keeps solutions away from the equilibrium `1`.
  The same estimate keeps every pulse solution below `1`.
* Between release times, a forward Gronwall estimate compares the pulse solution with the flow.
  During a pulse, `G(p_ε)` has derivative `f(p_ε) / g(p_ε) + cᵢ / ε`, so `G` increases by
  `cᵢ + O(ε)` once `p_ε` is kept below a level `q* < 1` uniformly in `ε`.
* Uniqueness: on each interval between release times an impulsive solution solves
  `p' = f(p)` with the right limit at the left end as initial value.

## References

* L. Almeida, J. Bellver-Arnau, Y. Privat and C. Rebelo, *Vector-borne disease outbreak control
  via instant releases*, Journal of Mathematical Biology 89:63 (2024), Section 3,
  Proposition 1 and equations (8)–(12), https://doi.org/10.1007/s00285-024-02159-9.
-/

@[expose] public section

namespace WantedExt.Biology.ImpulsiveMosquitoReleasesWanted

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-- The release rate
$u_\varepsilon(t) = \sum_i (c_i/\varepsilon)\,\mathbf 1_{[t_i, t_i+\varepsilon]}(t)$ of pulses
of width $\varepsilon$ starting at the release times $t_i$, each delivering its dose $c_i$ when
$\varepsilon > 0$; the intervals include both endpoints. -/
noncomputable def pulseRate {n : ℕ} (times doses : Fin n → ℝ) (ε t : ℝ) : ℝ :=
  ∑ i, (Icc (times i) (times i + ε)).indicator (fun _ => doses i / ε) t

/-- The combined dose at a release time, allowing coincident releases. -/
noncomputable def releaseAmount {n : ℕ} (times doses : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if times i = t then doses i else 0

/-- The coordinate `G(p) = ∫₀ᵖ dq / g(q)`, the antiderivative of `1 / g` vanishing at `0`, used on
`[0, 1)`. -/
noncomputable def releaseCoordinate (g : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ q in (0 : ℝ)..p, (g q)⁻¹

/-- `p` solves `p' = f(p) + u_ε(t) g(p)`, `p(0) = p₀`, on `t ≥ 0` in integral form, `u_ε` being the
pulse rate: for every `t ≥ 0`, `p(t) ∈ [0, 1]`, the right-hand side is integrable on `[0, t]`, and
`p(t) = p₀ + ∫₀ᵗ (f(p(s)) + u_ε(s) g(p(s))) ds`. So pulse endpoints need no derivative. -/
def IsPulseSolution {n : ℕ} (f g : ℝ → ℝ) (times doses : Fin n → ℝ)
    (p₀ ε : ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ici (0 : ℝ), p t ∈ Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => f (p s) + pulseRate times doses ε s * g (p s))
        volume 0 t ∧
      p t = p₀ + ∫ s in (0 : ℝ)..t, f (p s) + pulseRate times doses ε s * g (p s)

/-- `p` solves the impulsive system on `t ≥ 0`: `p(0) = p₀`; `p(t) ∈ [0, 1)`; `p' = f(p)` at every
`t ≥ 0` that is no release time (from the right at `0`); `p(tᵢ) = p(tᵢ⁻)` when `tᵢ > 0`; and
`p(tᵢ⁺) = Ginv(G(p(tᵢ)) + c(tᵢ))`, where `G` is the release coordinate and `c(tᵢ)` is the combined
dose at `tᵢ`. At time zero the pre-release value is the initial state. -/
def IsImpulsiveSolution {n : ℕ} (f g : ℝ → ℝ) (times doses : Fin n → ℝ)
    (p₀ : ℝ) (Ginv p : ℝ → ℝ) : Prop :=
  p 0 = p₀ ∧ (∀ t ∈ Ici (0 : ℝ), p t ∈ Ico (0 : ℝ) 1) ∧
    (∀ t ∈ Ici (0 : ℝ), (∀ i, t ≠ times i) →
      HasDerivWithinAt p (f (p t)) (Ici (0 : ℝ)) t) ∧
    (∀ i, 0 < times i → Tendsto p (𝓝[<] (times i)) (𝓝 (p (times i)))) ∧
    ∀ i, Tendsto p (𝓝[>] (times i))
      (𝓝 (Ginv (releaseCoordinate g (p (times i)) + releaseAmount times doses (times i))))

namespace Impl

variable {f g : ℝ → ℝ}

/-! ### Lipschitz bounds -/

private lemma exists_lipschitz {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc (0 : ℝ) 1)) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |φ x - φ y| ≤ L * |x - y| := by
  obtain ⟨K, hK⟩ := hφ.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine ⟨K + 1, by positivity, fun x hx y hy => ?_⟩
  have h := hK.dist_le_mul x hx y hy
  rw [Real.dist_eq, Real.dist_eq] at h
  nlinarith [abs_nonneg (x - y)]

private lemma le_mul_one_sub {φ : ℝ → ℝ} {L : ℝ}
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |φ x - φ y| ≤ L * |x - y|)
    (h1 : φ 1 = 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |φ x| ≤ L * (1 - x) := by
  have := hL x hx 1 ⟨zero_le_one, le_rfl⟩
  rwa [h1, sub_zero, abs_sub_comm x 1, abs_of_nonneg (by linarith [hx.2] : (0 : ℝ) ≤ 1 - x)] at this

/-! ### The release coordinate -/

private lemma releaseCoordinate_zero : releaseCoordinate g 0 = 0 := by
  simp [releaseCoordinate]

section Coordinate

variable (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) (hg_pos : ∀ p ∈ Ico (0 : ℝ) 1, 0 < g p)
include hg hg_pos

private lemma continuousOn_inv_g {b : ℝ} (hb : b < 1) : ContinuousOn (fun q => (g q)⁻¹) (Icc 0 b) :=
  (hg.continuousOn.mono (Icc_subset_Icc le_rfl hb.le)).inv₀ fun q hq =>
    (hg_pos q ⟨hq.1, hq.2.trans_lt hb⟩).ne'

private lemma intervalIntegrable_inv_g {a b c : ℝ} (ha : a ∈ Icc 0 c) (hb : b ∈ Icc 0 c)
    (hc : c < 1) :
    IntervalIntegrable (fun q => (g q)⁻¹) volume a b :=
  ((continuousOn_inv_g hg hg_pos hc).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma releaseCoordinate_sub {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) :
    releaseCoordinate g b - releaseCoordinate g a = ∫ q in a..b, (g q)⁻¹ := by
  have hc : max a b < 1 := max_lt ha.2 hb.2
  unfold releaseCoordinate
  exact intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_inv_g hg hg_pos ⟨le_rfl, ha.1.trans (le_max_left _ _)⟩
      ⟨hb.1, le_max_right _ _⟩ hc)
    (intervalIntegrable_inv_g hg hg_pos ⟨le_rfl, ha.1.trans (le_max_left _ _)⟩
      ⟨ha.1, le_max_left _ _⟩ hc)

private lemma strictMonoOn_releaseCoordinate :
    StrictMonoOn (releaseCoordinate g) (Ico (0 : ℝ) 1) := by
  intro a ha b hb hab
  have h := releaseCoordinate_sub hg hg_pos ha hb
  have hpos : 0 < ∫ q in a..b, (g q)⁻¹ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_inv_g hg hg_pos ⟨ha.1, hab.le⟩ ⟨ha.1.trans hab.le, le_rfl⟩ hb.2)
      (fun q hq => inv_pos.2 (hg_pos q ⟨ha.1.trans hq.1.le, hq.2.trans hb.2⟩)) hab
  linarith

private lemma releaseCoordinate_nonneg {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    0 ≤ releaseCoordinate g p := by
  rw [← releaseCoordinate_zero (g := g)]
  exact (strictMonoOn_releaseCoordinate hg hg_pos).monotoneOn ⟨le_rfl, zero_lt_one⟩ hp hp.1

private lemma continuousOn_releaseCoordinate {b : ℝ} (hb : b < 1) :
    ContinuousOn (releaseCoordinate g) (Icc 0 b) := by
  rcases lt_or_ge b 0 with hb0 | hb0
  · rw [Icc_eq_empty (not_le.2 hb0)]; exact continuousOn_empty _
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := b)
    (f := fun q => (g q)⁻¹)
    (by rw [uIcc_of_le hb0]; exact (continuousOn_inv_g hg hg_pos hb).integrableOn_Icc)
  rwa [uIcc_of_le hb0] at this

private lemma continuousWithinAt_releaseCoordinate {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    ContinuousWithinAt (releaseCoordinate g) (Ico 0 1) p := by
  set b := (p + 1) / 2
  have hb : b < 1 := by simp only [b]; linarith [hp.2]
  have hpb : p < b := by simp only [b]; linarith [hp.2]
  refine ((continuousOn_releaseCoordinate hg hg_pos hb) p ⟨hp.1, hpb.le⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  refine ⟨Iio b, isOpen_Iio, hpb, fun q hq => ⟨hq.2.1, hq.1.le⟩⟩

private lemma tendsto_releaseCoordinate {α : Type*} {l : Filter α} {x : α → ℝ} {p : ℝ}
    (hp : p ∈ Ico (0 : ℝ) 1) (hx : Tendsto x l (𝓝 p)) (hx' : ∀ᶠ a in l, x a ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun a => releaseCoordinate g (x a)) l (𝓝 (releaseCoordinate g p)) :=
  (continuousWithinAt_releaseCoordinate hg hg_pos hp).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hx, hx'⟩)

/-- Convergence in the release coordinate gives convergence of the states. -/
private lemma tendsto_of_tendsto_releaseCoordinate {α : Type*} {l : Filter α} {x : α → ℝ} {p : ℝ}
    (hp : p ∈ Ico (0 : ℝ) 1) (hx' : ∀ᶠ a in l, x a ∈ Ico (0 : ℝ) 1)
    (hx : Tendsto (fun a => releaseCoordinate g (x a)) l (𝓝 (releaseCoordinate g p))) :
    Tendsto x l (𝓝 p) := by
  have hmono := strictMonoOn_releaseCoordinate hg hg_pos
  rw [tendsto_order]
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with ha0 | ha0
    · filter_upwards [hx'] with y hy using ha0.trans_le hy.1
    · have haI : a ∈ Ico (0 : ℝ) 1 := ⟨ha0, ha.trans hp.2⟩
      filter_upwards [hx', (tendsto_order.1 hx).1 _ (hmono haI hp ha)] with y hy hyG
      by_contra hle
      exact (hmono.monotoneOn hy haI (not_lt.1 hle)).not_gt hyG
  · intro b hb
    set b' := min b ((p + 1) / 2)
    have hb'I : b' ∈ Ico (0 : ℝ) 1 :=
      ⟨hp.1.trans (le_min hb.le (by linarith [hp.2])), (min_le_right _ _).trans_lt
        (by linarith [hp.2])⟩
    have hpb' : p < b' := lt_min hb (by linarith [hp.2])
    filter_upwards [hx', (tendsto_order.1 hx).2 _ (hmono hp hb'I hpb')] with y hy hyG
    by_contra hle
    have : b' ≤ x y := (min_le_left _ _).trans (not_lt.1 hle)
    exact (hmono.monotoneOn hb'I hy this).not_gt hyG

/-- `G(p) ≥ -log(1 - p) / L`, where `L` is a Lipschitz constant of `g`. -/
private lemma log_le_releaseCoordinate (hg_one : g 1 = 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ p ∈ Ico (0 : ℝ) 1,
      Real.log (1 - p)⁻¹ / L ≤ releaseCoordinate g p := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz hg
  refine ⟨L, hL0, fun p hp => ?_⟩
  have hbound : ∀ q ∈ Icc 0 p, L⁻¹ * (1 - q)⁻¹ ≤ (g q)⁻¹ := by
    intro q hq
    have hq1 : q < 1 := hq.2.trans_lt hp.2
    have hgq := hg_pos q ⟨hq.1, hq1⟩
    have hle := le_mul_one_sub hL hg_one ⟨hq.1, hq1.le⟩
    rw [abs_of_pos hgq] at hle
    rw [← mul_inv]
    exact inv_anti₀ hgq hle
  have hint : ∫ q in (0 : ℝ)..p, L⁻¹ * (1 - q)⁻¹ = L⁻¹ * Real.log (1 - p)⁻¹ := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) (a := 0) (b := p) 1
    have h1p : (0 : ℝ) < 1 - p := by linarith [hp.2]
    rw [this, sub_zero, integral_inv_of_pos h1p one_pos, Real.log_div one_ne_zero h1p.ne',
      Real.log_one, zero_sub, Real.log_inv]
  calc Real.log (1 - p)⁻¹ / L = ∫ q in (0 : ℝ)..p, L⁻¹ * (1 - q)⁻¹ := by
        rw [hint, div_eq_inv_mul]
    _ ≤ releaseCoordinate g p := by
        unfold releaseCoordinate
        refine intervalIntegral.integral_mono_on hp.1 ?_
          (intervalIntegrable_inv_g hg hg_pos ⟨le_rfl, hp.1⟩ ⟨hp.1, le_rfl⟩ hp.2) hbound
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hp.1]
        exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ fun q hq =>
          ne_of_gt (show (0 : ℝ) < 1 - q by linarith [hq.2, hp.2]))

private lemma bijOn_releaseCoordinate (hg_one : g 1 = 0) :
    BijOn (releaseCoordinate g) (Ico (0 : ℝ) 1) (Ici (0 : ℝ)) := by
  refine ⟨fun p hp => releaseCoordinate_nonneg hg hg_pos hp,
    (strictMonoOn_releaseCoordinate hg hg_pos).injOn, fun y hy => ?_⟩
  obtain ⟨L, hL0, hL⟩ := log_le_releaseCoordinate hg hg_pos hg_one
  set b := 1 - Real.exp (-(L * y))
  have hb1 : b < 1 := by simp only [b]; linarith [Real.exp_pos (-(L * y))]
  have hb0 : 0 ≤ b := by
    simp only [b, sub_nonneg]
    exact Real.exp_le_one_iff.2 (by nlinarith [mem_Ici.1 hy])
  have hGb : y ≤ releaseCoordinate g b := by
    refine le_trans (le_of_eq ?_) (hL b ⟨hb0, hb1⟩)
    simp only [b, sub_sub_cancel, Real.log_inv, Real.log_exp, neg_neg]
    field_simp
  obtain ⟨c, hc, hGc⟩ := intermediate_value_Icc hb0
    (continuousOn_releaseCoordinate hg hg_pos hb1) ⟨by rw [releaseCoordinate_zero]; exact hy, hGb⟩
  exact ⟨c, ⟨hc.1, hc.2.trans_lt hb1⟩, hGc⟩

end Coordinate

/-! ### Staying below the equilibrium `1` -/

/-- **Backward Gronwall.** If `p(t₁) - p(s) = ∫ₛ^{t₁} h` with `h ≤ K (1 - p)` and `p ≤ 1` on
`[0, t₁]`, and `p(0) < 1`, then `p(t₁) < 1`. -/
private lemma lt_one_of_integral_eq {p h : ℝ → ℝ} {K t₁ : ℝ} (hK : 0 ≤ K) (ht₁ : 0 ≤ t₁)
    (hp : ContinuousOn p (Icc 0 t₁)) (hp1 : ∀ s ∈ Icc 0 t₁, p s ≤ 1)
    (heq : ∀ s ∈ Icc 0 t₁, p t₁ - p s = ∫ r in s..t₁, h r)
    (hint : ∀ s ∈ Icc 0 t₁, IntervalIntegrable h volume s t₁)
    (hh : ∀ r ∈ Icc 0 t₁, h r ≤ K * (1 - p r)) (h0 : p 0 < 1) : p t₁ < 1 := by
  by_contra hcon
  have hpt : p t₁ = 1 := le_antisymm (hp1 t₁ ⟨ht₁, le_rfl⟩) (not_lt.1 hcon)
  set u : ℝ → ℝ := fun σ => 1 - p (t₁ - σ) with hu_def
  have hmem : ∀ σ ∈ Icc 0 t₁, t₁ - σ ∈ Icc 0 t₁ := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hu_cont : ContinuousOn u (Icc 0 t₁) :=
    continuousOn_const.sub (hp.comp (continuousOn_const.sub continuousOn_id) hmem)
  have hu0 : ∀ σ ∈ Icc 0 t₁, 0 ≤ u σ := fun σ hσ => sub_nonneg.2 (hp1 _ (hmem σ hσ))
  have hu : ∀ σ ∈ Icc 0 t₁, u σ ≤ 0 + K * ∫ s in (0 : ℝ)..σ, u s := by
    intro σ hσ
    have hs := hmem σ hσ
    have h1 : u σ = ∫ r in (t₁ - σ)..t₁, h r := by
      rw [hu_def]; dsimp only; rw [← hpt]; exact heq _ hs
    have hle : t₁ - σ ≤ t₁ := by linarith [hσ.1]
    have h2 : ∫ r in (t₁ - σ)..t₁, h r ≤ ∫ r in (t₁ - σ)..t₁, K * (1 - p r) := by
      refine intervalIntegral.integral_mono_on hle (hint _ hs) ?_
        (fun r hr => hh r ⟨hs.1.trans hr.1, hr.2⟩)
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hle]
      exact continuousOn_const.mul (continuousOn_const.sub
        (hp.mono (Icc_subset_Icc hs.1 le_rfl)))
    have h3 : ∫ r in (t₁ - σ)..t₁, K * (1 - p r) = K * ∫ s in (0 : ℝ)..σ, u s := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have := intervalIntegral.integral_comp_sub_left (fun r => 1 - p r) (a := 0) (b := σ) t₁
      rw [sub_zero] at this
      exact this.symm
    linarith
  have hfin := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral hK hu_cont.integrableOn_Icc
    hu0 hu t₁ ⟨ht₁, le_rfl⟩
  rw [zero_mul] at hfin
  have hut : u t₁ = 1 - p 0 := by rw [hu_def]; simp
  linarith

/-- A solution of `z' = F(z)` stays above `c` if it starts there and `F ≥ 0` below `c`. -/
private lemma ge_of_hasDerivAt {z F : ℝ → ℝ} {c : ℝ} (hz : ∀ t, HasDerivAt z (F (z t)) t)
    (hF : ∀ x < c, 0 ≤ F x) (h0 : c ≤ z 0) : ∀ t, 0 ≤ t → c ≤ z t := by
  intro t₁ ht₁
  by_contra hlt
  push Not at hlt
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  set A : Set ℝ := Icc 0 t₁ ∩ {s | c ≤ z s} with hA
  have hAc : IsClosed A := isClosed_Icc.inter (isClosed_le continuous_const hzc)
  have hAne : A.Nonempty := ⟨0, ⟨le_rfl, ht₁⟩, h0⟩
  have hAbdd : BddAbove A := ⟨t₁, fun s hs => hs.1.2⟩
  have hs₀A : sSup A ∈ A := hAc.csSup_mem hAne hAbdd
  have hs₀t : sSup A < t₁ := by
    refine lt_of_le_of_ne hs₀A.1.2 fun h => ?_
    have := hs₀A.2
    rw [mem_ofPred_eq, h] at this
    exact absurd this (not_le.2 hlt)
  have hbelow : ∀ s ∈ Ioc (sSup A) t₁, z s < c := fun s hs => by
    by_contra h
    push Not at h
    exact absurd (le_csSup hAbdd ⟨⟨hs₀A.1.1.trans hs.1.le, hs.2⟩, h⟩) (not_le.2 hs.1)
  have hmono : MonotoneOn z (Icc (sSup A) t₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hzc.continuousOn
      (fun s _ => (hz s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hz s).deriv]
    exact hF _ (hbelow s ⟨hs.1, hs.2.le⟩)
  have := hmono ⟨le_rfl, hs₀t.le⟩ ⟨hs₀t.le, le_rfl⟩ hs₀t.le
  linarith [hs₀A.2.out]

/-- A solution of `z' = F(z)` stays below `c` if it starts there and `F ≤ 0` above `c`. -/
private lemma le_of_hasDerivAt {z F : ℝ → ℝ} {c : ℝ} (hz : ∀ t, HasDerivAt z (F (z t)) t)
    (hF : ∀ x, c < x → F x ≤ 0) (h0 : z 0 ≤ c) : ∀ t, 0 ≤ t → z t ≤ c := by
  intro t₁ ht₁
  by_contra hlt
  push Not at hlt
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  set A : Set ℝ := Icc 0 t₁ ∩ {s | z s ≤ c} with hA
  have hAc : IsClosed A := isClosed_Icc.inter (isClosed_le hzc continuous_const)
  have hAne : A.Nonempty := ⟨0, ⟨le_rfl, ht₁⟩, h0⟩
  have hAbdd : BddAbove A := ⟨t₁, fun s hs => hs.1.2⟩
  have hs₀A : sSup A ∈ A := hAc.csSup_mem hAne hAbdd
  have hs₀t : sSup A < t₁ := by
    refine lt_of_le_of_ne hs₀A.1.2 fun h => ?_
    have := hs₀A.2
    rw [mem_ofPred_eq, h] at this
    exact absurd this (not_le.2 hlt)
  have habove : ∀ s ∈ Ioc (sSup A) t₁, c < z s := fun s hs => by
    by_contra h
    push Not at h
    exact absurd (le_csSup hAbdd ⟨⟨hs₀A.1.1.trans hs.1.le, hs.2⟩, h⟩) (not_le.2 hs.1)
  have hmono : AntitoneOn z (Icc (sSup A) t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hzc.continuousOn
      (fun s _ => (hz s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hz s).deriv]
    exact hF _ (habove s ⟨hs.1, hs.2.le⟩)
  have := hmono ⟨le_rfl, hs₀t.le⟩ ⟨hs₀t.le, le_rfl⟩ hs₀t.le
  linarith [hs₀A.2.out]

/-! ### The flow of `p' = f(p)` on `[0, 1)` -/

private lemma exists_flow (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1)) (hf0 : 0 ≤ f 0) (hf1 : f 1 = 0) :
    ∃ φ : ℝ → ℝ → ℝ, ∀ x₀ ∈ Ico (0 : ℝ) 1, φ x₀ 0 = x₀ ∧
      (∀ t, 0 ≤ t → φ x₀ t ∈ Ico (0 : ℝ) 1) ∧
      ∀ t, 0 ≤ t → HasDerivAt (φ x₀) (f (φ x₀ t)) t := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz hf
  set P : ℝ → ℝ := fun x => (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) with hP
  have hPmem : ∀ x, P x ∈ Icc (0 : ℝ) 1 := fun x => (projIcc 0 1 zero_le_one x).2
  have hPid : ∀ x ∈ Icc (0 : ℝ) 1, P x = x := fun x hx => by
    simp [hP, projIcc_of_mem _ hx]
  have hPlip : ∀ x y, |P x - P y| ≤ |x - y| := fun x y => by
    have := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at this
    exact this
  set F : ℝ → ℝ := fun x => f (P x) with hF
  have hFlip : LipschitzWith ⟨L, hL0.le⟩ F := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [Real.dist_eq, hF]
    exact (hL _ (hPmem x) _ (hPmem y)).trans (mul_le_mul_of_nonneg_left (hPlip x y) hL0.le)
  have hFc : Continuous F := hFlip.continuous
  have hex := fun x₀ : ℝ =>
    (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
    (fun _ x => F x) 0 x₀ ⟨L, hL0.le⟩ (hFc.comp continuous_snd) fun _ => hFlip).exists
  choose φ hφ using hex
  refine ⟨φ, fun x₀ hx₀ => ?_⟩
  obtain ⟨h0, hd⟩ := hφ x₀
  have hge : ∀ t, 0 ≤ t → 0 ≤ φ x₀ t := ge_of_hasDerivAt hd (fun x hx => by
    simp only [hF, hP, projIcc_of_le_left _ hx.le]; exact hf0) (by rw [h0]; exact hx₀.1)
  have hle : ∀ t, 0 ≤ t → φ x₀ t ≤ 1 := le_of_hasDerivAt hd (fun x hx => by
    simp only [hF, hP, projIcc_of_right_le _ hx.le]; exact hf1.le) (by rw [h0]; exact hx₀.2.le)
  have hFeq : ∀ t, 0 ≤ t → F (φ x₀ t) = f (φ x₀ t) := fun t ht => by
    simp only [hF, hPid _ ⟨hge t ht, hle t ht⟩]
  have hcont : Continuous (φ x₀) := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  refine ⟨h0, fun t ht => ⟨hge t ht, ?_⟩, fun t ht => by rw [← hFeq t ht]; exact hd t⟩
  refine lt_one_of_integral_eq (h := fun r => F (φ x₀ r)) hL0.le ht hcont.continuousOn
    (fun s hs => hle s hs.1) (fun s _ => ?_) (fun s _ => (hFc.comp hcont).intervalIntegrable _ _)
    (fun r hr => ?_) (by rw [h0]; exact hx₀.2)
  · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((hFc.comp hcont).intervalIntegrable _ _)).symm
  · rw [hFeq r hr.1]
    exact (le_abs_self _).trans (le_mul_one_sub hL hf1 ⟨hge r hr.1, hle r hr.1⟩)


/-! ### Pulse solutions -/

section Pulse

variable {n : ℕ} {times doses : Fin n → ℝ}

private lemma pulseRate_nonneg (hdoses : ∀ i, 0 ≤ doses i) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ pulseRate times doses ε t :=
  Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => div_nonneg (hdoses i) hε.le) t

private lemma pulseRate_le (hdoses : ∀ i, 0 ≤ doses i) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    pulseRate times doses ε t ≤ (∑ i, doses i) / ε := by
  rw [pulseRate, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases ht : t ∈ Icc (times i) (times i + ε)
  · rw [indicator_of_mem ht]
  · rw [indicator_of_notMem ht]; exact div_nonneg (hdoses i) hε.le

/-- The derivative of a function given by an integral equation, where the integrand is
continuous. -/
private lemma hasDerivAt_of_integral_eq {p h : ℝ → ℝ} {p₀ r : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hrU : r ∈ U) (hU0 : U ⊆ Ioi 0)
    (heq : ∀ t ∈ Ici (0 : ℝ), IntervalIntegrable h volume 0 t ∧ p t = p₀ + ∫ s in (0 : ℝ)..t, h s)
    (hc : ContinuousOn h U) : HasDerivAt p (h r) r := by
  have hr0 : 0 ≤ r := (hU0 hrU).le
  have hd := (intervalIntegral.integral_hasDerivAt_right (heq r hr0).1
    (hc.stronglyMeasurableAtFilter hU r hrU) (hc.continuousAt (hU.mem_nhds hrU))).const_add p₀
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hrU] with t ht
  exact (heq t (mem_Ici.2 (mem_Ioi.1 (hU0 ht)).le)).2

variable {f g : ℝ → ℝ} {p₀ ε : ℝ} {p : ℝ → ℝ}

private lemma pulseSol_zero (hs : IsPulseSolution f g times doses p₀ ε p) : p 0 = p₀ := by
  simpa using (hs.2 0 (mem_Ici.2 le_rfl)).2

private lemma pulseSol_intervalIntegrable (hs : IsPulseSolution f g times doses p₀ ε p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s => f (p s) + pulseRate times doses ε s * g (p s)) volume a b :=
  ((hs.2 a ha).1.symm).trans (hs.2 b hb).1

private lemma pulseSol_sub (hs : IsPulseSolution f g times doses p₀ ε p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p b - p a = ∫ s in a..b, f (p s) + pulseRate times doses ε s * g (p s) := by
  rw [(hs.2 a ha).2, (hs.2 b hb).2, add_sub_add_left_eq_sub]
  exact intervalIntegral.integral_interval_sub_left (hs.2 b hb).1 (hs.2 a ha).1

private lemma pulseSol_continuousOn (hs : IsPulseSolution f g times doses p₀ ε p) :
    ContinuousOn p (Ici 0) := by
  intro t ht
  have hT : (0 : ℝ) ≤ t + 1 := by linarith [mem_Ici.1 ht]
  have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0)
    (b := t + 1) (f := fun s => f (p s) + pulseRate times doses ε s * g (p s))
    (by
      rw [uIcc_of_le hT]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 (hs.2 (t + 1) hT).1)
  rw [uIcc_of_le hT] at hprim
  have hcont : ContinuousOn p (Icc 0 (t + 1)) :=
    (continuousOn_const.add hprim).congr fun s hs' => (hs.2 s hs'.1).2
  refine (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio (t + 1), isOpen_Iio, mem_Iio.2 (by linarith), fun s hs' => ⟨hs'.2, hs'.1.le⟩⟩

private lemma pulseSol_mem (hs : IsPulseSolution f g times doses p₀ ε p) {t : ℝ} (ht : 0 ≤ t) :
    p t ∈ Icc (0 : ℝ) 1 := hs.1 t ht

/-- Every pulse solution stays below the equilibrium `1`. -/
private lemma pulseSol_lt_one (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) (hg_pos : ∀ p ∈ Ico (0 : ℝ) 1, 0 < g p)
    (hf_one : f 1 = 0) (hg_one : g 1 = 0) (hp₀ : p₀ < 1) (hdoses : ∀ i, 0 ≤ doses i)
    (hε : 0 < ε) (hs : IsPulseSolution f g times doses p₀ ε p) {t : ℝ} (ht : 0 ≤ t) :
    p t < 1 := by
  obtain ⟨Lf, hLf0, hLf⟩ := exists_lipschitz hf
  obtain ⟨Lg, hLg0, hLg⟩ := exists_lipschitz hg
  set U := (∑ i, doses i) / ε
  have hU : 0 ≤ U := div_nonneg (Finset.sum_nonneg fun i _ => hdoses i) hε.le
  refine lt_one_of_integral_eq (K := Lf + U * Lg) (by positivity) ht
    ((pulseSol_continuousOn hs).mono fun s hs' => hs'.1) (fun s hs' => (pulseSol_mem hs hs'.1).2)
    (fun s hs' => pulseSol_sub hs hs'.1 ht) (fun s hs' => pulseSol_intervalIntegrable hs hs'.1 ht)
    (fun r hr => ?_)
    (by rw [pulseSol_zero hs]; exact hp₀)
  have hmem := pulseSol_mem hs hr.1
  have h1 := le_mul_one_sub hLf hf_one hmem
  have h2 := le_mul_one_sub hLg hg_one hmem
  have hg0 : 0 ≤ g (p r) := by
    rcases eq_or_lt_of_le hmem.2 with h | h
    · rw [h, hg_one]
    · exact (hg_pos _ ⟨hmem.1, h⟩).le
  have hu0 := pulseRate_nonneg (times := times) hdoses hε r
  have hu := pulseRate_le (times := times) hdoses hε r
  have h1p : 0 ≤ 1 - p r := by linarith [hmem.2]
  rw [abs_of_nonneg hg0] at h2
  calc f (p r) + pulseRate times doses ε r * g (p r)
      ≤ Lf * (1 - p r) + U * (Lg * (1 - p r)) := by
        gcongr
        · exact (le_abs_self _).trans h1
    _ = (Lf + U * Lg) * (1 - p r) := by ring

end Pulse

/-! ### Between pulses -/

section Segments

variable {n : ℕ} {times doses : Fin n → ℝ} {f g : ℝ → ℝ} {p₀ : ℝ}

/-- **Between pulses, pulse solutions follow the flow.** If the pulse solutions start at
`σ(ε) → a` with values tending to `y`, and no pulse acts on `(σ(ε), s)`, they converge at `s` to the
solution `ψ` of `ψ' = f(ψ)` with `ψ(a) = y`. -/
private lemma tendsto_flow_segment (hfc : ContinuousOn f (Icc (0 : ℝ) 1)) {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    {P : ℝ → ℝ → ℝ} (hP : ∀ ε, 0 < ε → IsPulseSolution f g times doses p₀ ε (P ε))
    {ψ : ℝ → ℝ} {a s y : ℝ} (ha : 0 ≤ a)
    (hψ : ∀ t, a ≤ t → HasDerivAt ψ (f (ψ t)) t) (hψmem : ∀ t, a ≤ t → ψ t ∈ Icc (0 : ℝ) 1)
    (hψa : ψ a = y) {σ : ℝ → ℝ} (hσ : Tendsto σ (𝓝[>] 0) (𝓝 a))
    (hσa : ∀ᶠ ε in 𝓝[>] 0, a ≤ σ ε ∧ σ ε < s)
    (hstart : Tendsto (fun ε => P ε (σ ε)) (𝓝[>] 0) (𝓝 y))
    (hzero : ∀ᶠ ε in 𝓝[>] 0, ∀ r ∈ Ioo (σ ε) s, pulseRate times doses ε r = 0) :
    Tendsto (fun ε => P ε s) (𝓝[>] 0) (𝓝 (ψ s)) := by
  have hψc : ContinuousOn ψ (Ici a) := fun t ht => (hψ t ht).continuousAt.continuousWithinAt
  have hfψ : ContinuousOn (fun t => f (ψ t)) (Ici a) :=
    hfc.comp hψc fun t ht => hψmem t ht
  have key : ∀ᶠ ε in 𝓝[>] 0,
      |P ε s - ψ s| ≤ |P ε (σ ε) - ψ (σ ε)| * Real.exp (L * (s - a)) := by
    filter_upwards [hσa, hzero, self_mem_nhdsWithin] with ε hσε hz hε
    obtain ⟨hσ1, hσ2⟩ := hσε
    have hs := hP ε hε
    have hPc := pulseSol_continuousOn hs
    have hfP : ContinuousOn (fun t => f (P ε t)) (Ici 0) :=
      hfc.comp hPc fun t ht => pulseSol_mem hs ht
    set σ' := σ ε with hσ'
    set E : ℝ → ℝ := fun r => |P ε (σ' + r) - ψ (σ' + r)| with hE_def
    set T := s - σ' with hT_def
    have hT : 0 ≤ T := by linarith
    have hsub : ∀ r ∈ Icc 0 T, Icc σ' (σ' + r) ⊆ Ici a ∩ Ici 0 := fun r hr x hx =>
      ⟨hσ1.trans hx.1, ha.trans (hσ1.trans hx.1)⟩
    have hPeq : ∀ r ∈ Icc 0 T, P ε (σ' + r) - P ε σ' = ∫ x in σ'..σ' + r, f (P ε x) := by
      intro r hr
      rw [pulseSol_sub hs (by linarith) (by linarith [hr.1])]
      refine intervalIntegral.integral_congr_uIoo fun x hx => ?_
      rw [uIoo_of_le (by linarith [hr.1])] at hx
      rw [hz x ⟨hx.1, by linarith [hx.2, hr.2]⟩, zero_mul, add_zero]
    have hψeq : ∀ r ∈ Icc 0 T, ψ (σ' + r) - ψ σ' = ∫ x in σ'..σ' + r, f (ψ x) := by
      intro r hr
      have hle : σ' ≤ σ' + r := by linarith [hr.1]
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hψ x ?_) ?_
      · rw [uIcc_of_le hle] at hx; exact hσ1.trans hx.1
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hle]
        exact hfψ.mono fun x hx => (hsub r hr hx).1
    have hE : ∀ r ∈ Icc 0 T, E r ≤ E 0 + L * ∫ x in (0 : ℝ)..r, E x := by
      intro r hr
      have hle : σ' ≤ σ' + r := by linarith [hr.1]
      have hint1 : IntervalIntegrable (fun x => f (P ε x)) volume σ' (σ' + r) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hle]
        exact hfP.mono fun x hx => (hsub r hr hx).2
      have hint2 : IntervalIntegrable (fun x => f (ψ x)) volume σ' (σ' + r) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hle]
        exact hfψ.mono fun x hx => (hsub r hr hx).1
      have h1 : P ε (σ' + r) - ψ (σ' + r) =
          (P ε σ' - ψ σ') + ∫ x in σ'..σ' + r, (f (P ε x) - f (ψ x)) := by
        rw [intervalIntegral.integral_sub hint1 hint2]
        linarith [hPeq r hr, hψeq r hr]
      have h2 : |∫ x in σ'..σ' + r, (f (P ε x) - f (ψ x))| ≤
          ∫ x in σ'..σ' + r, L * |P ε x - ψ x| := by
        refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
        refine intervalIntegral.integral_mono_on hle (hint1.sub hint2).abs ?_ fun x hx =>
          hL _ (pulseSol_mem hs (hsub r hr hx).2) _ (hψmem x (hsub r hr hx).1)
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hle]
        exact continuousOn_const.mul ((hPc.mono fun x hx => (hsub r hr hx).2).sub
          (hψc.mono fun x hx => (hsub r hr hx).1)).abs
      have h3 : ∫ x in σ'..σ' + r, L * |P ε x - ψ x| = L * ∫ x in (0 : ℝ)..r, E x := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have := intervalIntegral.integral_comp_add_left (fun x => |P ε x - ψ x|) (a := 0)
          (b := r) σ'
        rw [add_zero] at this
        exact this.symm
      have hE0 : E 0 = |P ε σ' - ψ σ'| := by simp [hE_def]
      rw [hE0]
      calc E r = |(P ε σ' - ψ σ') + ∫ x in σ'..σ' + r, (f (P ε x) - f (ψ x))| := by
            rw [hE_def]; dsimp only; rw [h1]
        _ ≤ |P ε σ' - ψ σ'| + |∫ x in σ'..σ' + r, (f (P ε x) - f (ψ x))| := abs_add_le _ _
        _ ≤ |P ε σ' - ψ σ'| + L * ∫ x in (0 : ℝ)..r, E x := by rw [← h3]; linarith
    have hEc : ContinuousOn E (Icc 0 T) := by
      have hmap : MapsTo (fun r => σ' + r) (Icc 0 T) (Ici a ∩ Ici 0) := fun r hr =>
        ⟨mem_Ici.2 (by linarith [hr.1]), mem_Ici.2 (by linarith [hr.1])⟩
      exact ((hPc.comp (continuousOn_const.add continuousOn_id) fun r hr => (hmap hr).2).sub
        (hψc.comp (continuousOn_const.add continuousOn_id) fun r hr => (hmap hr).1)).abs
    have hfin := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral hL0.le hEc.integrableOn_Icc
      (fun r _ => abs_nonneg _) hE T ⟨hT, le_rfl⟩
    have hET : E T = |P ε s - ψ s| := by simp [hE_def, hT_def]
    have hE0 : E 0 = |P ε σ' - ψ σ'| := by simp [hE_def]
    rw [hET, hE0] at hfin
    refine hfin.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _))
    exact mul_le_mul_of_nonneg_left (by linarith) hL0.le
  have h1 : Tendsto (fun ε => ψ (σ ε)) (𝓝[>] 0) (𝓝 y) := by
    rw [← hψa]
    exact (hψc a (mem_Ici.2 le_rfl)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hσ, hσa.mono fun ε h => h.1⟩)
  have hlim : Tendsto (fun ε => |P ε (σ ε) - ψ (σ ε)| * Real.exp (L * (s - a))) (𝓝[>] 0)
      (𝓝 0) := by
    have := ((hstart.sub h1).abs).mul_const (Real.exp (L * (s - a)))
    simpa using this
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (key.mono fun ε h => by rwa [Real.dist_eq]) hlim

end Segments

/-! ### During a pulse -/

section PulseStep

variable {n : ℕ} {times doses : Fin n → ℝ} {f g : ℝ → ℝ} {p₀ : ℝ}

private lemma hasDerivWithinAt_releaseCoordinate (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    (hg_pos : ∀ p ∈ Ico (0 : ℝ) 1, 0 < g p) {b x : ℝ} (hb : b < 1) (hx : x ∈ Icc 0 b) :
    HasDerivWithinAt (releaseCoordinate g) (g x)⁻¹ (Icc 0 b) x := by
  have : Fact (x ∈ Icc 0 b) := ⟨hx⟩
  have hb0 : 0 ≤ b := hx.1.trans hx.2
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (intervalIntegrable_inv_g hg hg_pos ⟨le_rfl, hb0⟩ hx hb)
    ((continuousOn_inv_g hg hg_pos hb).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
    ((continuousOn_inv_g hg hg_pos hb) x hx)

/-- **The release coordinate during a pulse.** While the release rate is `c / ε`,
`G(p_ε)` increases at the rate `c / ε + f(p_ε) / g(p_ε)`. -/
private lemma releaseCoordinate_pulse (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) (hg_pos : ∀ p ∈ Ico (0 : ℝ) 1, 0 < g p)
    {ε : ℝ} {P : ℝ → ℝ} (hs : IsPulseSolution f g times doses p₀ ε P)
    (hlt : ∀ t, 0 ≤ t → P t < 1) {τ c s : ℝ} (hτ : 0 ≤ τ) (hτs : τ ≤ s) (hsε : s ≤ τ + ε)
    (hrate : ∀ r ∈ Ioo τ (τ + ε), pulseRate times doses ε r = c / ε) :
    releaseCoordinate g (P s) - releaseCoordinate g (P τ) =
      c / ε * (s - τ) + ∫ r in τ..s, f (P r) / g (P r) := by
  have hPc := pulseSol_continuousOn hs
  have hmemI : ∀ t, 0 ≤ t → P t ∈ Ico (0 : ℝ) 1 := fun t ht => ⟨(pulseSol_mem hs ht).1, hlt t ht⟩
  have hfP : ContinuousOn (fun t => f (P t)) (Ici 0) :=
    hf.continuousOn.comp hPc fun t ht => pulseSol_mem hs ht
  have hgP : ContinuousOn (fun t => g (P t)) (Ici 0) :=
    hg.continuousOn.comp hPc fun t ht => pulseSol_mem hs ht
  have hgP0 : ∀ t, 0 ≤ t → g (P t) ≠ 0 := fun t ht => (hg_pos _ (hmemI t ht)).ne'
  have hsub : Icc τ s ⊆ Ici 0 := fun x hx => hτ.trans hx.1
  set D : ℝ → ℝ := fun r => (g (P r))⁻¹ * (f (P r) + c / ε * g (P r)) with hD
  have hDc : ContinuousOn D (Icc τ s) :=
    ((hgP.mono hsub).inv₀ fun x hx => hgP0 x (hsub hx)).mul
      ((hfP.mono hsub).add (continuousOn_const.mul (hgP.mono hsub)))
  have hderiv : ∀ r ∈ Ioo τ s, HasDerivAt (fun t => releaseCoordinate g (P t)) (D r) r := by
    intro r hr
    have hr0 : 0 < r := hτ.trans_lt hr.1
    have hU : Ioo τ (τ + ε) ⊆ Ioi 0 := fun x hx => hτ.trans_lt hx.1
    have hrU : r ∈ Ioo τ (τ + ε) := ⟨hr.1, hr.2.trans_le hsε⟩
    have hcU : ContinuousOn (fun t => f (P t) + pulseRate times doses ε t * g (P t))
        (Ioo τ (τ + ε)) := by
      have hUI : Ioo τ (τ + ε) ⊆ Ici 0 := fun x hx => mem_Ici.2 (mem_Ioi.1 (hU hx)).le
      refine ((hfP.mono hUI).add ((continuousOn_const (c := c / ε)).mul (hgP.mono hUI))).congr
        fun x hx => ?_
      simp only [hrate x hx, Pi.add_apply, Pi.mul_apply]
    have hPd := hasDerivAt_of_integral_eq isOpen_Ioo hrU hU hs.2 hcU
    simp only [hrate r hrU] at hPd
    set b := (P r + 1) / 2
    have hPr := hmemI r hr0.le
    have hb : b < 1 := by simp only [b]; linarith [hPr.2]
    have hPb : P r < b := by simp only [b]; linarith [hPr.2]
    have hGd := hasDerivWithinAt_releaseCoordinate hg hg_pos hb ⟨hPr.1, hPb.le⟩
    have hev : ∀ᶠ t in 𝓝 r, P t ∈ Icc 0 b := by
      have hPca : ContinuousAt P r := hPc.continuousAt (Ici_mem_nhds hr0)
      filter_upwards [hPca.eventually (gt_mem_nhds hPb), Ioi_mem_nhds hr0] with t ht ht0
      exact ⟨(pulseSol_mem hs (le_of_lt ht0)).1, ht.le⟩
    exact hGd.comp_hasDerivAt r hPd hev
  have hGc : ContinuousOn (fun t => releaseCoordinate g (P t)) (Icc τ s) := fun r hr =>
    (continuousWithinAt_releaseCoordinate hg hg_pos (hmemI r (hsub hr))).comp
      ((hPc r (hsub hr)).mono hsub) fun x hx => hmemI x (hsub hx)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτs hGc hderiv
    (hDc.intervalIntegrable_of_Icc hτs)
  have hDeq : ∀ r ∈ Icc τ s, D r = f (P r) / g (P r) + c / ε := fun r hr => by
    have := hgP0 r (hsub hr)
    simp only [hD]
    field_simp
  have hint : IntervalIntegrable (fun r => f (P r) / g (P r)) volume τ s :=
    ((hfP.mono hsub).div (hgP.mono hsub) fun x hx => hgP0 x (hsub hx)).intervalIntegrable_of_Icc
      hτs
  rw [← hFTC, intervalIntegral.integral_congr (g := fun r => f (P r) / g (P r) + c / ε)
    (fun r hr => by rw [uIcc_of_le hτs] at hr; exact hDeq r hr),
    intervalIntegral.integral_add hint intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- **A pulse in the limit.** If the pulse solutions tend to `a` at the start `τ` of a pulse of
total dose `c`, then `G(p_ε(τ + ε)) → G(a) + c`. -/
private lemma tendsto_pulse_step (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) (hg_pos : ∀ p ∈ Ico (0 : ℝ) 1, 0 < g p)
    (hf_one : f 1 = 0) (hg_one : g 1 = 0)
    {P : ℝ → ℝ → ℝ} (hP : ∀ ε, 0 < ε → IsPulseSolution f g times doses p₀ ε (P ε))
    (hlt : ∀ ε, 0 < ε → ∀ t, 0 ≤ t → P ε t < 1)
    {τ c a : ℝ} (hτ : 0 ≤ τ) (hc : 0 ≤ c) (ha : a ∈ Ico (0 : ℝ) 1)
    (hrate : ∀ᶠ ε in 𝓝[>] 0, ∀ r ∈ Ioo τ (τ + ε), pulseRate times doses ε r = c / ε)
    (hstart : Tendsto (fun ε => P ε τ) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun ε => releaseCoordinate g (P ε (τ + ε))) (𝓝[>] 0)
      (𝓝 (releaseCoordinate g a + c)) := by
  have hbij := bijOn_releaseCoordinate hg hg_pos hg_one
  have hmono := strictMonoOn_releaseCoordinate hg hg_pos
  obtain ⟨q, hq, hGq⟩ := hbij.surjOn (show releaseCoordinate g a + c + 1 ∈ Ici (0 : ℝ) from
    mem_Ici.2 (by linarith [releaseCoordinate_nonneg hg hg_pos ha]))
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hq.1)
    (hg.continuousOn.mono (Icc_subset_Icc le_rfl hq.2.le) : ContinuousOn g (Icc 0 q))
  set m := g xm
  have hm : 0 < m := hg_pos xm ⟨hxm.1, hxm.2.trans_lt hq.2⟩
  obtain ⟨Lf, hLf0, hLf⟩ := exists_lipschitz hf
  have hfb : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ Lf := fun x hx =>
    (le_mul_one_sub hLf hf_one hx).trans (by nlinarith [hx.1])
  set M := Lf / m
  have hM : 0 ≤ M := div_nonneg hLf0.le hm.le
  have hmemI : ∀ ε, 0 < ε → ∀ t, 0 ≤ t → P ε t ∈ Ico (0 : ℝ) 1 := fun ε hε t ht =>
    ⟨(pulseSol_mem (hP ε hε) ht).1, hlt ε hε t ht⟩
  have hGstart : Tendsto (fun ε => releaseCoordinate g (P ε τ)) (𝓝[>] 0)
      (𝓝 (releaseCoordinate g a)) :=
    tendsto_releaseCoordinate hg hg_pos ha hstart
      (eventually_mem_nhdsWithin.mono fun ε hε => hmemI ε hε τ hτ)
  -- the integrand bound below the level `q`
  have hbound : ∀ ε, 0 < ε → ∀ x, 0 ≤ x → P ε x ≤ q → |f (P ε x) / g (P ε x)| ≤ M := by
    intro ε hε x hx hxq
    have hmem := pulseSol_mem (hP ε hε) hx
    have hgx : m ≤ g (P ε x) := hmin ⟨hmem.1, hxq⟩
    rw [abs_div, abs_of_pos (hm.trans_le hgx)]
    exact div_le_div₀ hLf0.le (hfb _ hmem) hm hgx
  have hεM : Tendsto (fun ε : ℝ => ε * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const M
  have key : ∀ᶠ ε in 𝓝[>] 0, |releaseCoordinate g (P ε (τ + ε)) - (releaseCoordinate g a + c)| ≤
      |releaseCoordinate g (P ε τ) - releaseCoordinate g a| + ε * M := by
    filter_upwards [hrate, self_mem_nhdsWithin,
      (tendsto_order.1 hGstart).2 _ (by linarith : releaseCoordinate g a <
        releaseCoordinate g a + 1 / 2),
      (tendsto_order.1 hεM).2 _ (by norm_num : (0 : ℝ) < 1 / 2)] with ε hr hε hG hεm
    have hε0 : (0 : ℝ) < ε := hε
    have hs := hP ε hε0
    have hPc := pulseSol_continuousOn hs
    have hid := fun s (hτs : τ ≤ s) (hsε : s ≤ τ + ε) =>
      releaseCoordinate_pulse hf hg hg_pos hs (hlt ε hε0) hτ hτs hsε hr
    have hτq : P ε τ < q := by
      by_contra hle
      have := hmono.monotoneOn hq (hmemI ε hε0 τ hτ) (not_lt.1 hle)
      linarith
    -- the solution stays below `q` during the pulse
    have hbelow : ∀ x ∈ Icc τ (τ + ε), P ε x ≤ q := by
      by_contra hcon
      push Not at hcon
      obtain ⟨x₀, hx₀, hx₀q⟩ := hcon
      have hcont : ContinuousOn (P ε) (Icc τ (τ + ε)) := hPc.mono fun x hx => hτ.trans hx.1
      set B := Icc τ (τ + ε) ∩ P ε ⁻¹' Ici q
      have hBc : IsClosed B := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hBne : B.Nonempty := ⟨x₀, hx₀, hx₀q.le⟩
      have hBbdd : BddBelow B := ⟨τ, fun x hx => hx.1.1⟩
      have hs₁ : sInf B ∈ B := hBc.csInf_mem hBne hBbdd
      set s₁ := sInf B
      have hτs₁ : τ < s₁ := lt_of_le_of_ne hs₁.1.1 fun h => by
        have := hs₁.2; rw [← h] at this; exact absurd (mem_Ici.1 this) (not_le.2 hτq)
      have hlow : ∀ x ∈ Ico τ s₁, P ε x < q := fun x hx => by
        by_contra hle
        exact absurd (csInf_le hBbdd ⟨⟨hx.1, hx.2.le.trans hs₁.1.2⟩, not_lt.1 hle⟩)
          (not_le.2 hx.2)
      have hPs₁ : P ε s₁ = q := by
        refine le_antisymm ?_ hs₁.2
        by_contra hgt
        push Not at hgt
        obtain ⟨r, hr', hPr⟩ := intermediate_value_Icc hτs₁.le
          (hcont.mono (Icc_subset_Icc le_rfl hs₁.1.2)) ⟨hτq.le, hgt.le⟩
        have hrs : s₁ ≤ r := csInf_le hBbdd ⟨⟨hr'.1, hr'.2.trans hs₁.1.2⟩, hPr.symm.le⟩
        have : r = s₁ := le_antisymm hr'.2 hrs
        rw [this] at hPr
        linarith
      have hle_q : ∀ x ∈ Icc τ s₁, P ε x ≤ q := fun x hx => by
        rcases eq_or_lt_of_le hx.2 with h | h
        · rw [h, hPs₁]
        · exact (hlow x ⟨hx.1, h⟩).le
      have hint := hid s₁ hτs₁.le hs₁.1.2
      have hintb : |∫ r in τ..s₁, f (P ε r) / g (P ε r)| ≤ M * |s₁ - τ| := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ) (b := s₁) (C := M)
          (f := fun r => f (P ε r) / g (P ε r)) fun x hx => by
            rw [uIoc_of_le hτs₁.le] at hx
            rw [Real.norm_eq_abs]
            exact hbound ε hε0 x (hτ.trans hx.1.le) (hle_q x ⟨hx.1.le, hx.2⟩)
        rwa [Real.norm_eq_abs] at this
      have hcs : c / ε * (s₁ - τ) ≤ c := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hε0]
        exact mul_le_mul_of_nonneg_left (by linarith [hs₁.1.2]) hc
      rw [abs_of_nonneg (by linarith : 0 ≤ s₁ - τ)] at hintb
      have hMs : M * (s₁ - τ) ≤ ε * M := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith [hs₁.1.2]) hM
      have := (le_abs_self _).trans hintb
      rw [hPs₁, hGq] at hint
      linarith
    have hint := hid (τ + ε) (by linarith) le_rfl
    have hintb : |∫ r in τ..τ + ε, f (P ε r) / g (P ε r)| ≤ M * |τ + ε - τ| := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ) (b := τ + ε) (C := M)
        (f := fun r => f (P ε r) / g (P ε r)) fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx
          rw [Real.norm_eq_abs]
          exact hbound ε hε0 x (hτ.trans hx.1.le) (hbelow x ⟨hx.1.le, hx.2⟩)
      rwa [Real.norm_eq_abs] at this
    rw [add_sub_cancel_left, abs_of_pos hε0] at hintb
    have hce : c / ε * (τ + ε - τ) = c := by rw [add_sub_cancel_left]; field_simp
    rw [hce] at hint
    calc |releaseCoordinate g (P ε (τ + ε)) - (releaseCoordinate g a + c)|
        = |(releaseCoordinate g (P ε τ) - releaseCoordinate g a) +
            ∫ r in τ..τ + ε, f (P ε r) / g (P ε r)| := by congr 1; linarith
      _ ≤ |releaseCoordinate g (P ε τ) - releaseCoordinate g a| +
            |∫ r in τ..τ + ε, f (P ε r) / g (P ε r)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hlim : Tendsto (fun ε => |releaseCoordinate g (P ε τ) - releaseCoordinate g a| + ε * M)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hGstart.sub_const (releaseCoordinate g a)).abs).add hεM
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (key.mono fun ε h => by rwa [Real.dist_eq]) hlim

end PulseStep

/-! ### The impulsive solution -/

section Construction

/-- The number of the first `m` release times `rel 0 < rel 1 < ⋯` that lie before `t`. -/
private noncomputable def idx (m : ℕ) (rel : ℕ → ℝ) (t : ℝ) : ℕ :=
  ((Finset.range m).filter fun j => rel j < t).card

/-- The start of the `j`-th interval between releases: `0`, then the release times. -/
private def startT (rel : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => rel j

/-- The state just after the `j`-th release (the initial state for `j = 0`). -/
private noncomputable def post (φ : ℝ → ℝ → ℝ) (Ginv G amt : ℝ → ℝ) (rel : ℕ → ℝ) (p₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | j + 1 => Ginv (G (φ (post φ Ginv G amt rel p₀ j) (rel j - startT rel j)) + amt (rel j))

/-- The impulsive solution: the flow from the last post-release state. -/
private noncomputable def impSol (φ : ℝ → ℝ → ℝ) (Ginv G amt : ℝ → ℝ) (m : ℕ) (rel : ℕ → ℝ)
    (p₀ t : ℝ) :
    ℝ :=
  φ (post φ Ginv G amt rel p₀ (idx m rel t)) (t - startT rel (idx m rel t))

variable {m : ℕ} {rel : ℕ → ℝ}

private lemma idx_le (t : ℝ) : idx m rel t ≤ m :=
  (Finset.card_filter_le _ _).trans (Finset.card_range m).le

private lemma lt_idx_iff (hmono : ∀ j k, j < k → k < m → rel j < rel k) {j : ℕ} (hj : j < m)
    (t : ℝ) :
    j < idx m rel t ↔ rel j < t := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hsub : (Finset.range m).filter (fun k => rel k < t) ⊆ Finset.range j := fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      by_contra hkj
      push Not at hkj
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · linarith [hk.2]
      · linarith [hmono j k hlt hk.1, hk.2]
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    unfold idx at h
    omega
  · intro h
    have hsub : Finset.range (j + 1) ⊆ (Finset.range m).filter (fun k => rel k < t) :=
      fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        refine ⟨by omega, ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hk) with rfl | hlt
        · exact h
        · exact (hmono k j hlt hj).trans h
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    unfold idx
    omega

private lemma idx_eq (hmono : ∀ j k, j < k → k < m → rel j < rel k) {j : ℕ} (hjm : j ≤ m) {t : ℝ}
    (hlo : ∀ k, j = k + 1 → rel k < t) (hhi : j < m → t ≤ rel j) : idx m rel t = j := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hjm with rfl | hlt
    · exact idx_le t
    · by_contra h
      push Not at h
      exact absurd ((lt_idx_iff hmono hlt t).1 h) (not_lt.2 (hhi hlt))
  · rcases j with _ | k
    · exact Nat.zero_le _
    · exact (lt_idx_iff hmono (by omega) t).2 (hlo k rfl)

private lemma le_rel_of_idx (hmono : ∀ j k, j < k → k < m → rel j < rel k) {t : ℝ} {j : ℕ}
    (h : idx m rel t = j) (hj : j < m) : t ≤ rel j := by
  by_contra hlt
  push Not at hlt
  have := (lt_idx_iff hmono hj t).2 hlt
  omega

private lemma rel_lt_of_idx (hmono : ∀ j k, j < k → k < m → rel j < rel k) {t : ℝ} {k : ℕ}
    (h : idx m rel t = k + 1) : rel k < t :=
  (lt_idx_iff hmono (by have := idx_le (m := m) (rel := rel) t; omega) t).1 (by omega)

private lemma startT_le_of_idx (hmono : ∀ j k, j < k → k < m → rel j < rel k) {t : ℝ} (ht : 0 ≤ t) :
    startT rel (idx m rel t) ≤ t := by
  rcases h : idx m rel t with _ | k
  · exact ht
  · exact (rel_lt_of_idx hmono h).le

private lemma startT_nonneg (hrel0 : ∀ j, 0 ≤ rel j) (j : ℕ) : 0 ≤ startT rel j := by
  rcases j with _ | k
  · exact le_rfl
  · exact hrel0 k

private lemma startT_le_rel (hmono : ∀ j k, j < k → k < m → rel j < rel k) (hrel0 : ∀ j, 0 ≤ rel j)
    {j : ℕ} (hj : j < m) : startT rel j ≤ rel j := by
  rcases j with _ | k
  · exact hrel0 0
  · exact (hmono k (k + 1) (by omega) hj).le

private lemma post_mem {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {Ginv G amt : ℝ → ℝ} {p₀ : ℝ}
    (hmono : ∀ j k, j < k → k < m → rel j < rel k) (hrel0 : ∀ j, 0 ≤ rel j)
    (hφ : ∀ x₀ ∈ Ico (0 : ℝ) 1, φ x₀ 0 = x₀ ∧ (∀ t, 0 ≤ t → φ x₀ t ∈ Ico (0 : ℝ) 1) ∧
      ∀ t, 0 ≤ t → HasDerivAt (φ x₀) (f (φ x₀ t)) t)
    (hGinv : MapsTo Ginv (Ici 0) (Ico (0 : ℝ) 1)) (hG0 : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ G x)
    (hamt : ∀ t, 0 ≤ amt t) (hp₀ : p₀ ∈ Ico (0 : ℝ) 1) :
    ∀ j ≤ m, post φ Ginv G amt rel p₀ j ∈ Ico (0 : ℝ) 1 := by
  intro j
  induction j with
  | zero => intro _; exact hp₀
  | succ k ih =>
    intro hk
    have hmem := ih (by omega)
    have hφk := (hφ _ hmem).2.1 _ (sub_nonneg.2 (startT_le_rel hmono hrel0 (by omega : k < m)))
    exact hGinv (mem_Ici.2 (add_nonneg (hG0 _ hφk) (hamt _)))

/-- On the `j`-th interval the impulsive solution is the flow from the `j`-th post-release
state. -/
private lemma impSol_eq {φ : ℝ → ℝ → ℝ} {Ginv G amt : ℝ → ℝ} {p₀ t : ℝ} {j : ℕ}
    (h : idx m rel t = j) :
    impSol φ Ginv G amt m rel p₀ t = φ (post φ Ginv G amt rel p₀ j) (t - startT rel j) := by
  rw [impSol, h]

private lemma idx_rel (hmono : ∀ j k, j < k → k < m → rel j < rel k) {j : ℕ} (hj : j < m) :
    idx m rel (rel j) = j :=
  idx_eq hmono hj.le (fun k hk => hmono k j (by omega) hj) fun _ => le_rfl

/-- `idx` is constant on a left neighbourhood of a release time. -/
private lemma eventually_idx_left (hmono : ∀ j k, j < k → k < m → rel j < rel k) {j : ℕ}
    (hj : j < m) :
    ∀ᶠ s in 𝓝[<] (rel j), idx m rel s = j := by
  rcases j with _ | k
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact idx_eq hmono hj.le (fun k hk => by omega) fun _ => (mem_Iio.1 hs).le
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (hmono k (k + 1) (by omega) hj))] with s hs hs'
    exact idx_eq hmono hj.le (fun k' hk' => by
      obtain rfl : k' = k := by omega
      exact hs') fun _ => (mem_Iio.1 hs).le

/-- `idx` is constant on a right neighbourhood of a release time. -/
private lemma eventually_idx_right (hmono : ∀ j k, j < k → k < m → rel j < rel k) {j : ℕ}
    (hj : j < m) :
    ∀ᶠ s in 𝓝[>] (rel j), idx m rel s = j + 1 := by
  by_cases hj1 : j + 1 < m
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (hmono j (j + 1) (by omega) hj1))] with s hs hs'
    exact idx_eq hmono (by omega) (fun k hk => by
      obtain rfl : k = j := by omega
      exact hs) fun _ => (mem_Iio.1 hs').le
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact idx_eq hmono (by omega) (fun k hk => by
      obtain rfl : k = j := by omega
      exact hs) fun h => absurd h hj1

/-- `idx` is constant near a time that is not a release time. -/
private lemma eventually_idx (hmono : ∀ j k, j < k → k < m → rel j < rel k) {t : ℝ}
    (ht : ∀ j < m, t ≠ rel j) : ∀ᶠ s in 𝓝 t, idx m rel s = idx m rel t := by
  set j := idx m rel t with hj
  have hjm : j ≤ m := idx_le t
  have hhi : ∀ᶠ s in 𝓝 t, j < m → s ≤ rel j := by
    by_cases hjm' : j < m
    · have hlt : t < rel j := lt_of_le_of_ne (le_rel_of_idx hmono hj.symm hjm') (ht j hjm')
      filter_upwards [Iio_mem_nhds hlt] with s hs using fun _ => (mem_Iio.1 hs).le
    · exact Eventually.of_forall fun s h => absurd h hjm'
  have hlo : ∀ᶠ s in 𝓝 t, ∀ k, j = k + 1 → rel k < s := by
    rcases hj' : j with _ | k
    · exact Eventually.of_forall fun s k hk => by omega
    · have := rel_lt_of_idx hmono (hj.symm.trans hj')
      filter_upwards [Ioi_mem_nhds this] with s hs k' hk'
      obtain rfl : k' = k := by omega
      exact hs
  filter_upwards [hhi, hlo] with s h1 h2
  exact idx_eq hmono hjm (fun k hk => h2 k hk) h1

/-- **The impulsive solution solves the impulsive system.** -/
private lemma isImpulsiveSolution_impSol {n : ℕ} {times doses : Fin n → ℝ} {f g : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {Ginv : ℝ → ℝ} {p₀ : ℝ}
    (hmono : ∀ j k, j < k → k < m → rel j < rel k) (hrel0 : ∀ j, 0 ≤ rel j)
    (hrel : ∀ j < m, ∃ i, times i = rel j) (htimes : ∀ i, ∃ j < m, rel j = times i)
    (hφ : ∀ x₀ ∈ Ico (0 : ℝ) 1, φ x₀ 0 = x₀ ∧ (∀ t, 0 ≤ t → φ x₀ t ∈ Ico (0 : ℝ) 1) ∧
      ∀ t, 0 ≤ t → HasDerivAt (φ x₀) (f (φ x₀ t)) t)
    (hGinv : MapsTo Ginv (Ici 0) (Ico (0 : ℝ) 1))
    (hG0 : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ releaseCoordinate g x)
    (hamt : ∀ t, 0 ≤ releaseAmount times doses t) (hp₀ : p₀ ∈ Ico (0 : ℝ) 1) :
    IsImpulsiveSolution f g times doses p₀ Ginv
      (impSol φ Ginv (releaseCoordinate g) (releaseAmount times doses) m rel p₀) := by
  set q := impSol φ Ginv (releaseCoordinate g) (releaseAmount times doses) m rel p₀ with hq
  set ψ : ℕ → ℝ → ℝ := fun j t =>
    φ (post φ Ginv (releaseCoordinate g) (releaseAmount times doses) rel p₀ j) (t - startT rel j)
    with hψ
  have hpost := post_mem hmono hrel0 hφ hGinv hG0 hamt hp₀
  have hψd : ∀ j ≤ m, ∀ t, startT rel j ≤ t → HasDerivAt (ψ j) (f (ψ j t)) t := fun j hj t ht =>
    ((hφ _ (hpost j hj)).2.2 _ (sub_nonneg.2 ht)).comp_sub_const t (startT rel j)
  have hqψ : ∀ t, q t = ψ (idx m rel t) t := fun t => impSol_eq rfl
  refine ⟨?_, fun t ht => ?_, fun t ht hne => ?_, fun i _ => ?_, fun i => ?_⟩
  · rw [hqψ, idx_eq hmono (Nat.zero_le m) (fun k hk => by omega) fun _ => hrel0 0]
    simpa [hψ, startT, post] using (hφ p₀ hp₀).1
  · rw [hqψ]
    exact (hφ _ (hpost _ (idx_le t))).2.1 _ (sub_nonneg.2 (startT_le_of_idx hmono ht))
  · have ht' : ∀ j < m, t ≠ rel j := fun j hj h => by
      obtain ⟨i, hi⟩ := hrel j hj
      exact hne i (h.trans hi.symm)
    have hd := hψd _ (idx_le t) t (startT_le_of_idx hmono ht)
    rw [← hqψ] at hd
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hqψ t)
    exact nhdsWithin_le_nhds ((eventually_idx hmono ht').mono fun s hs => by rw [hqψ s, hs])
  · obtain ⟨j, hj, hji⟩ := htimes i
    rw [← hji]
    have hidx := idx_rel hmono hj
    have hc := (hψd j hj.le (rel j) (startT_le_rel hmono hrel0 hj)).continuousAt
    rw [hqψ (rel j), hidx]
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [eventually_idx_left hmono hj] with s hs
    rw [hqψ s, hs]
  · obtain ⟨j, hj, hji⟩ := htimes i
    rw [← hji]
    have hidx := idx_rel hmono hj
    have hc := (hψd (j + 1) hj (rel j) le_rfl).continuousAt
    have hval : ψ (j + 1) (rel j) =
        Ginv (releaseCoordinate g (q (rel j)) + releaseAmount times doses (rel j)) := by
      have h1 : ψ (j + 1) (rel j) =
          post φ Ginv (releaseCoordinate g) (releaseAmount times doses) rel p₀ (j + 1) := by
        simp only [hψ, startT, sub_self]
        exact (hφ _ (hpost (j + 1) hj)).1
      rw [h1, hqψ (rel j), hidx]
      rfl
    rw [← hval]
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [eventually_idx_right hmono hj] with s hs
    rw [hqψ s, hs]

end Construction

/-! ### Uniqueness -/

section Uniqueness

/-- A solution of `q' = f(q)` on `(a, t)` with right limit `y` at `a`, continuous from the left
at `t`, agrees at `t` with the flow from `y`. -/
private lemma eq_flow_of_tendsto {f : ℝ → ℝ} (hfc : ContinuousOn f (Icc (0 : ℝ) 1)) {L : ℝ}
    (hL0 : 0 < L)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    {q ψ : ℝ → ℝ} {a t y : ℝ} (hat : a < t) (hy : y ∈ Icc (0 : ℝ) 1)
    (hqmem : ∀ s ∈ Ioc a t, q s ∈ Icc (0 : ℝ) 1)
    (hqd : ∀ s ∈ Ioo a t, HasDerivAt q (f (q s)) s)
    (hqt : ContinuousWithinAt q (Iic t) t) (hqa : Tendsto q (𝓝[>] a) (𝓝 y))
    (hψd : ∀ s, a ≤ s → HasDerivAt ψ (f (ψ s)) s) (hψmem : ∀ s, a ≤ s → ψ s ∈ Icc (0 : ℝ) 1)
    (hψa : ψ a = y) : q t = ψ t := by
  set q' : ℝ → ℝ := fun s => if s = a then y else q s with hq'
  have hq'a : q' a = y := by simp [hq']
  have hq'eq : ∀ s, s ≠ a → q' s = q s := fun s hs => by simp [hq', hs]
  have hev : ∀ s, a < s → q' =ᶠ[𝓝 s] q := fun s hs =>
    (eventually_ne_nhds hs.ne').mono fun x hx => hq'eq x hx
  have hq'd : ∀ s ∈ Ioo a t, HasDerivAt q' (f (q' s)) s := fun s hs => by
    rw [hq'eq s hs.1.ne']
    exact (hqd s hs).congr_of_eventuallyEq (hev s hs.1)
  have hlim' : Tendsto q' (𝓝[>] a) (𝓝 y) :=
    hqa.congr' (eventually_nhdsWithin_of_forall fun s hs => (hq'eq s (ne_of_gt hs)).symm)
  have hq'da : HasDerivWithinAt q' (f y) (Ici a) a := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo a t)
      (fun s hs => (hq'd s hs).differentiableAt.differentiableWithinAt) ?_
      (Ioo_mem_nhdsGT hat) ?_
    · rw [ContinuousWithinAt, hq'a]
      exact hlim'.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
    · have hfq : Tendsto (fun x => f (q x)) (𝓝[>] a) (𝓝 (f y)) :=
        (hfc y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hqa, by
          filter_upwards [Ioo_mem_nhdsGT hat] with x hx using hqmem x ⟨hx.1, hx.2.le⟩⟩)
      refine hfq.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hat] with x hx
      rw [(hq'd x hx).deriv, hq'eq x hx.1.ne']
  have hcont : ContinuousOn q' (Icc a t) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | has
    · exact hq'da.continuousWithinAt.mono Icc_subset_Ici_self
    rcases eq_or_lt_of_le hs.2 with rfl | hst
    · refine (hqt.congr_of_eventuallyEq (nhdsWithin_le_nhds (hev s has)) (hq'eq s has.ne')).mono
        Icc_subset_Iic_self
    · exact (hq'd s ⟨has, hst⟩).continuousAt.continuousWithinAt
  have hLip : LipschitzOnWith ⟨L, hL0.le⟩ f (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun x hx z hz => by
      rw [Real.dist_eq, Real.dist_eq]; exact hL x hx z hz
  have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun _ x => f x)
    (s := fun _ => Icc (0 : ℝ) 1) (fun _ _ => hLip) hcont
    (fun s hs => by
      rcases eq_or_lt_of_le hs.1 with rfl | has
      · rw [hq'a]; exact hq'da
      · exact (hq'd s ⟨has, hs.2⟩).hasDerivWithinAt)
    (fun s hs => by
      rcases eq_or_lt_of_le hs.1 with rfl | has
      · rw [hq'a]; exact hy
      · rw [hq'eq s has.ne']; exact hqmem s ⟨has, hs.2.le⟩)
    (fun s hs => (hψd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hψd s hs.1).hasDerivWithinAt) (fun s hs => hψmem s hs.1) (by rw [hq'a, hψa])
  have h := huniq ⟨hat.le, le_rfl⟩
  rwa [hq'eq t hat.ne'] at h

variable {m : ℕ} {rel : ℕ → ℝ}

/-- **Uniqueness of the impulsive solution.** -/
private lemma eqOn_impSol {n : ℕ} {times doses : Fin n → ℝ} {f g : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {Ginv : ℝ → ℝ} {p₀ : ℝ} (hfc : ContinuousOn f (Icc (0 : ℝ) 1)) {L : ℝ}
    (hL0 : 0 < L) (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    (hmono : ∀ j k, j < k → k < m → rel j < rel k) (hrel0 : ∀ j, 0 ≤ rel j)
    (hrel : ∀ j < m, ∃ i, times i = rel j) (htimes : ∀ i, ∃ j < m, rel j = times i)
    (hφ : ∀ x₀ ∈ Ico (0 : ℝ) 1, φ x₀ 0 = x₀ ∧ (∀ t, 0 ≤ t → φ x₀ t ∈ Ico (0 : ℝ) 1) ∧
      ∀ t, 0 ≤ t → HasDerivAt (φ x₀) (f (φ x₀ t)) t)
    (hGinv : MapsTo Ginv (Ici 0) (Ico (0 : ℝ) 1))
    (hG0 : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ releaseCoordinate g x)
    (hamt : ∀ t, 0 ≤ releaseAmount times doses t) (hp₀ : p₀ ∈ Ico (0 : ℝ) 1)
    {q : ℝ → ℝ} (hq : IsImpulsiveSolution f g times doses p₀ Ginv q) :
    EqOn q (impSol φ Ginv (releaseCoordinate g) (releaseAmount times doses) m rel p₀)
      (Ici 0) := by
  set p := impSol φ Ginv (releaseCoordinate g) (releaseAmount times doses) m rel p₀ with hp
  set ψ : ℕ → ℝ → ℝ := fun j t =>
    φ (post φ Ginv (releaseCoordinate g) (releaseAmount times doses) rel p₀ j) (t - startT rel j)
    with hψ
  have hpost := post_mem hmono hrel0 hφ hGinv hG0 hamt hp₀
  have hψd : ∀ j ≤ m, ∀ t, startT rel j ≤ t → HasDerivAt (ψ j) (f (ψ j t)) t := fun j hj t ht =>
    ((hφ _ (hpost j hj)).2.2 _ (sub_nonneg.2 ht)).comp_sub_const t (startT rel j)
  have hψmem : ∀ j ≤ m, ∀ t, startT rel j ≤ t → ψ j t ∈ Icc (0 : ℝ) 1 := fun j hj t ht =>
    Ico_subset_Icc_self ((hφ _ (hpost j hj)).2.1 _ (sub_nonneg.2 ht))
  have hψ0 : ∀ j ≤ m, ψ j (startT rel j) = post φ Ginv (releaseCoordinate g)
      (releaseAmount times doses) rel p₀ j := fun j hj => by
    simp only [hψ, sub_self]; exact (hφ _ (hpost j hj)).1
  have hpψ : ∀ t, p t = ψ (idx m rel t) t := fun t => impSol_eq rfl
  have hqmem : ∀ s, 0 ≤ s → q s ∈ Icc (0 : ℝ) 1 := fun s hs => Ico_subset_Icc_self (hq.2.1 s hs)
  -- times that are not release times
  have hnotrel : ∀ s, (∀ j < m, s ≠ rel j) → ∀ i, s ≠ times i := fun s hs i h => by
    obtain ⟨j, hj, hji⟩ := htimes i
    exact hs j hj (h.trans hji.symm)
  have hqd : ∀ s, 0 < s → (∀ j < m, s ≠ rel j) → HasDerivAt q (f (q s)) s := fun s hs hne =>
    (hq.2.2.1 s hs.le (hnotrel s hne)).hasDerivAt (Ici_mem_nhds hs)
  have hqt : ∀ t, 0 < t → ContinuousWithinAt q (Iic t) t := by
    intro t ht
    by_cases hrt : ∃ j < m, t = rel j
    · obtain ⟨j, hj, rfl⟩ := hrt
      obtain ⟨i, hi⟩ := hrel j hj
      have := hq.2.2.2.1 i (by rw [hi]; exact ht)
      rw [hi] at this
      exact continuousWithinAt_Iio_iff_Iic.1 this
    · push Not at hrt
      exact (hqd t ht hrt).continuousAt.continuousWithinAt
  -- induction over the intervals between releases
  have key : ∀ j ≤ m, ∀ t, 0 ≤ t → idx m rel t = j → q t = p t := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hjm t ht hidx
    rw [hpψ t, hidx]
    -- the times strictly inside the interval are not release times
    have hinside : ∀ s, startT rel j < s → s < t → ∀ k < m, s ≠ rel k := by
      intro s hs1 hs2 k hk hsk
      subst hsk
      rcases lt_or_ge k j with hkj | hkj
      · rcases j with _ | j'
        · omega
        · have : rel k ≤ rel j' := by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hkj) with rfl | hlt
            · exact le_rfl
            · exact (hmono k j' hlt (by omega)).le
          simp only [startT] at hs1
          linarith
      · have hjm' : j < m := lt_of_le_of_lt hkj hk
        have := le_rel_of_idx hmono hidx hjm'
        have : rel j ≤ rel k := by
          rcases eq_or_lt_of_le hkj with rfl | hlt
          · exact le_rfl
          · exact (hmono j k hlt hk).le
        linarith
    rcases eq_or_lt_of_le (startT_le_of_idx hmono ht) with hst | hst
    · -- `t` is the start of its interval: only `t = 0`, `j = 0`
      rw [hidx] at hst
      rcases j with _ | k
      · simp only [startT] at hst
        subst hst
        rw [hq.1]
        exact (hψ0 0 (Nat.zero_le m)).symm
      · exact absurd (rel_lt_of_idx hmono hidx)
          (by simp only [startT] at hst; rw [hst]; exact lt_irrefl _)
    · rw [hidx] at hst
      -- the right limit at the start of the interval
      have hlim : Tendsto q (𝓝[>] (startT rel j))
          (𝓝 (post φ Ginv (releaseCoordinate g) (releaseAmount times doses) rel p₀ j)) := by
        rcases j with _ | k
        · -- no release at `0`
          have hne : ∀ k < m, (0 : ℝ) ≠ rel k := fun k hk h => by
            have := le_rel_of_idx hmono hidx (by omega : 0 < m)
            have h0 : rel 0 ≤ rel k := by
              rcases Nat.eq_zero_or_pos k with rfl | hk0
              · exact le_rfl
              · exact (hmono 0 k hk0 hk).le
            simp only [startT] at hst
            linarith
          have hd := hq.2.2.1 0 (mem_Ici.2 le_rfl) (hnotrel 0 hne)
          have := hd.continuousWithinAt
          rw [ContinuousWithinAt, hq.1] at this
          simpa [startT, post] using this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
        · have hk : k < m := by have := idx_le (m := m) (rel := rel) t; omega
          obtain ⟨i, hi⟩ := hrel k hk
          have hlimq := hq.2.2.2.2 i
          rw [hi] at hlimq
          have hqk : q (rel k) = ψ k (rel k) := by
            rw [ih k (by omega) (by omega) (rel k) (hrel0 k) (idx_rel hmono hk), hpψ,
              idx_rel hmono hk]
          rw [hqk] at hlimq
          exact hlimq
      exact eq_flow_of_tendsto hfc hL0 hL hst (Ico_subset_Icc_self (hpost j hjm))
        (fun s hs => hqmem s ((startT_nonneg hrel0 j).trans hs.1.le))
        (fun s hs => hqd s ((startT_nonneg hrel0 j).trans_lt hs.1) (hinside s hs.1 hs.2))
        (hqt t ((startT_nonneg hrel0 j).trans_lt hst)) hlim (hψd j hjm) (hψmem j hjm)
        (hψ0 j hjm)
  exact fun t ht => key _ (idx_le t) t ht rfl

end Uniqueness

/-! ### Convergence -/

section Convergence

variable {m : ℕ} {rel : ℕ → ℝ}

/-- The time at which the pulse solutions are compared with the `j`-th post-release state:
`0`, then the ends `rel k + ε` of the pulses. -/
private def pulseEnd (rel : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, ε => rel k + ε

/-- **Pulse solutions converge to the impulsive solution.** -/
private lemma tendsto_impSol {n : ℕ} {times doses : Fin n → ℝ} {f g : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {Ginv : ℝ → ℝ} {p₀ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1)) (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    (hg_pos : ∀ p ∈ Ico (0 : ℝ) 1, 0 < g p) (hf_one : f 1 = 0) (hg_one : g 1 = 0)
    (hmono : ∀ j k, j < k → k < m → rel j < rel k) (hrel0 : ∀ j, 0 ≤ rel j)
    (htimes : ∀ i, ∃ j < m, rel j = times i)
    (hφ : ∀ x₀ ∈ Ico (0 : ℝ) 1, φ x₀ 0 = x₀ ∧ (∀ t, 0 ≤ t → φ x₀ t ∈ Ico (0 : ℝ) 1) ∧
      ∀ t, 0 ≤ t → HasDerivAt (φ x₀) (f (φ x₀ t)) t)
    (hGinv : MapsTo Ginv (Ici 0) (Ico (0 : ℝ) 1))
    (hinv : InvOn Ginv (releaseCoordinate g) (Ico (0 : ℝ) 1) (Ici 0))
    (hdoses : ∀ i, 0 ≤ doses i) (hp₀ : p₀ ∈ Ico (0 : ℝ) 1)
    {P : ℝ → ℝ → ℝ} (hP : ∀ ε, 0 < ε → IsPulseSolution f g times doses p₀ ε (P ε)) :
    ∀ t ∈ Ici (0 : ℝ), Tendsto (fun ε => P ε t) (𝓝[>] 0)
      (𝓝 (impSol φ Ginv (releaseCoordinate g) (releaseAmount times doses) m rel p₀ t)) := by
  set p := impSol φ Ginv (releaseCoordinate g) (releaseAmount times doses) m rel p₀ with hp
  set ψ : ℕ → ℝ → ℝ := fun j t =>
    φ (post φ Ginv (releaseCoordinate g) (releaseAmount times doses) rel p₀ j) (t - startT rel j)
    with hψ
  have hG0 : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ releaseCoordinate g x :=
    fun x hx => releaseCoordinate_nonneg hg hg_pos hx
  have hamt : ∀ t, 0 ≤ releaseAmount times doses t := fun t =>
    Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hdoses i]
  have hpost := post_mem hmono hrel0 hφ hGinv hG0 hamt hp₀
  have hψd : ∀ j ≤ m, ∀ t, startT rel j ≤ t → HasDerivAt (ψ j) (f (ψ j t)) t := fun j hj t ht =>
    ((hφ _ (hpost j hj)).2.2 _ (sub_nonneg.2 ht)).comp_sub_const t (startT rel j)
  have hψmemI : ∀ j ≤ m, ∀ t, startT rel j ≤ t → ψ j t ∈ Ico (0 : ℝ) 1 := fun j hj t ht =>
    (hφ _ (hpost j hj)).2.1 _ (sub_nonneg.2 ht)
  have hψ0 : ∀ j ≤ m, ψ j (startT rel j) = post φ Ginv (releaseCoordinate g)
      (releaseAmount times doses) rel p₀ j := fun j hj => by
    simp only [hψ, sub_self]; exact (hφ _ (hpost j hj)).1
  have hpψ : ∀ t, p t = ψ (idx m rel t) t := fun t => impSol_eq rfl
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz hf
  have hlt : ∀ ε, 0 < ε → ∀ t, 0 ≤ t → P ε t < 1 := fun ε hε t ht =>
    pulseSol_lt_one hf hg hg_pos hf_one hg_one hp₀.2 hdoses hε (hP ε hε) ht
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have key : ∀ j ≤ m,
      Tendsto (fun ε => P ε (pulseEnd rel j ε)) (𝓝[>] 0)
        (𝓝 (post φ Ginv (releaseCoordinate g) (releaseAmount times doses) rel p₀ j)) ∧
      ∀ t, 0 ≤ t → idx m rel t = j → Tendsto (fun ε => P ε t) (𝓝[>] 0) (𝓝 (p t)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hH : Tendsto (fun ε => P ε (pulseEnd rel 0 ε)) (𝓝[>] 0)
          (𝓝 (post φ Ginv (releaseCoordinate g) (releaseAmount times doses) rel p₀ 0)) :=
        tendsto_const_nhds.congr' (hpos.mono fun ε hε => (pulseSol_zero (hP ε hε)).symm)
      refine ⟨hH, fun t ht hidx => ?_⟩
      rw [hpψ t, hidx]
      rcases eq_or_lt_of_le ht with rfl | ht0
      · have : ψ 0 0 = p₀ := hψ0 0 (Nat.zero_le m)
        rw [this]
        exact hH
      · refine tendsto_flow_segment hf.continuousOn hL0 hL hP le_rfl (hψd 0 (Nat.zero_le m))
          (fun s hs => Ico_subset_Icc_self (hψmemI 0 (Nat.zero_le m) s hs)) (hψ0 0 (Nat.zero_le m))
          (tendsto_const_nhds (x := (0 : ℝ))) (Eventually.of_forall fun _ => ⟨le_rfl, ht0⟩) hH ?_
        refine Eventually.of_forall fun ε r hr => Finset.sum_eq_zero fun i _ => ?_
        obtain ⟨k, hk, hki⟩ := htimes i
        refine indicator_of_notMem (fun hmem => ?_) _
        have h1 : t ≤ rel 0 := le_rel_of_idx hmono hidx (by omega)
        have h2 : rel 0 ≤ rel k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · exact le_rfl
          · exact (hmono 0 k hk0 hk).le
        have := hmem.1
        rw [← hki] at this
        linarith [hr.2]
    | succ k ih =>
      intro hk
      obtain ⟨_, hR⟩ := ih (by omega)
      have hkm : k < m := by omega
      -- the pulse at `rel k`
      set a := ψ k (rel k) with ha
      have haI : a ∈ Ico (0 : ℝ) 1 := hψmemI k hkm.le _ (startT_le_rel hmono hrel0 hkm)
      have hpa : p (rel k) = a := by rw [hpψ, idx_rel hmono hkm]
      have hstart := hR (rel k) (hrel0 k) (idx_rel hmono hkm)
      rw [hpa] at hstart
      have hrate : ∀ᶠ ε in 𝓝[>] 0, ∀ r ∈ Ioo (rel k) (rel k + ε),
          pulseRate times doses ε r = releaseAmount times doses (rel k) / ε := by
        have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, times i ≠ rel k → ε < |times i - rel k| := by
          rw [Filter.eventually_all]
          intro i
          by_cases hi : times i = rel k
          · exact Eventually.of_forall fun _ h => absurd hi h
          · have hpos' : (0 : ℝ) < |times i - rel k| := abs_pos.2 (sub_ne_zero.2 hi)
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos')] with ε hε _ using hε
        filter_upwards [hall, hpos] with ε hε hε0 r hr
        rw [pulseRate, releaseAmount, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : times i = rel k
        · simp only [hi, ↓reduceIte]
          rw [indicator_of_mem (show r ∈ Icc (rel k) (rel k + ε) from ⟨hr.1.le, hr.2.le⟩)]
        · simp only [hi, ↓reduceIte, zero_div]
          rw [indicator_of_notMem]
          intro hmem
          have := hε i hi
          rcases lt_or_gt_of_ne hi with hlt' | hgt
          · rw [abs_of_neg (by linarith)] at this
            linarith [hmem.2, hr.1]
          · rw [abs_of_pos (by linarith)] at this
            linarith [hmem.1, hr.2]
      have hstep := tendsto_pulse_step hf hg hg_pos hf_one hg_one hP hlt (hrel0 k) (hamt _) haI
        hrate hstart
      have hpostk : post φ Ginv (releaseCoordinate g) (releaseAmount times doses) rel p₀ (k + 1) =
          Ginv (releaseCoordinate g a + releaseAmount times doses (rel k)) := rfl
      have hGpost : releaseCoordinate g
          (post φ Ginv (releaseCoordinate g) (releaseAmount times doses) rel p₀ (k + 1)) =
          releaseCoordinate g a + releaseAmount times doses (rel k) := by
        rw [hpostk]
        exact hinv.2 (mem_Ici.2 (add_nonneg (hG0 a haI) (hamt _)))
      have hH : Tendsto (fun ε => P ε (pulseEnd rel (k + 1) ε)) (𝓝[>] 0)
          (𝓝 (post φ Ginv (releaseCoordinate g) (releaseAmount times doses) rel p₀ (k + 1))) := by
        refine tendsto_of_tendsto_releaseCoordinate hg hg_pos (hpost (k + 1) hk) ?_ ?_
        · filter_upwards [hpos] with ε hε
          exact ⟨(pulseSol_mem (hP ε hε) (by simp only [pulseEnd]; linarith [hrel0 k])).1,
            hlt ε hε _ (by simp only [pulseEnd]; linarith [hrel0 k])⟩
        · rw [hGpost]; exact hstep
      refine ⟨hH, fun t ht hidx => ?_⟩
      rw [hpψ t, hidx]
      have hkt : rel k < t := rel_lt_of_idx hmono hidx
      refine tendsto_flow_segment hf.continuousOn hL0 hL hP (hrel0 k) (hψd (k + 1) hk)
        (fun s hs => Ico_subset_Icc_self (hψmemI (k + 1) hk s hs)) (hψ0 (k + 1) hk) ?_ ?_ hH ?_
      · have : Tendsto (fun ε : ℝ => rel k + ε) (𝓝[>] 0) (𝓝 (rel k + 0)) :=
          tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.add tendsto_id)
        rw [add_zero] at this
        exact this
      · filter_upwards [hpos, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hkt))] with ε hε hε'
        simp only [pulseEnd]
        exact ⟨by linarith, by linarith [mem_Iio.1 hε']⟩
      · filter_upwards [hpos] with ε hε r hr
        refine Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hmem => ?_) _
        obtain ⟨k', hk', hki⟩ := htimes i
        simp only [pulseEnd] at hr
        rw [← hki] at hmem
        rcases lt_or_ge k' (k + 1) with hlt' | hge
        · have : rel k' ≤ rel k := by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt') with rfl | hlt''
            · exact le_rfl
            · exact (hmono k' k hlt'' hkm).le
          linarith [hmem.2, hr.1]
        · have hk1 : k + 1 < m := by omega
          have h1 : t ≤ rel (k + 1) := le_rel_of_idx hmono hidx hk1
          have h2 : rel (k + 1) ≤ rel k' := by
            rcases eq_or_lt_of_le hge with rfl | hlt''
            · exact le_rfl
            · exact (hmono (k + 1) k' hlt'' hk').le
          linarith [hmem.1, hr.2]
  exact fun t ht => (key _ (idx_le t)).2 t ht rfl

end Convergence

end Impl

/-- **Impulsive limit of short mosquito releases, for release times in any order.** Let `f`
and `g` be `C¹` on `[0, 1]`, with `g > 0` on `[0, 1)`, `f(0) ≥ 0` and `f(1) = g(1) = 0`, and let
`p₀ ∈ [0, 1)`. Take nonnegative doses at release times `tᵢ ≥ 0`, listed in any order and possibly
repeated, and for every `ε > 0` a solution `pε ε` of `p' = f(p) + uε g(p)`, `p(0) = p₀`, in the
sense of `IsPulseSolution`. Then the release coordinate `G` maps `[0, 1)` bijectively onto
`[0, ∞)`, and there are an inverse `Ginv` of `G` mapping `[0, ∞)` into `[0, 1)` and an impulsive
solution `p` (`IsImpulsiveSolution`) such that every `pε ε` stays in `[0, 1)` on `t ≥ 0`,
`pε ε t → p t` as `ε → 0⁺` for every `t ≥ 0`, and every impulsive solution with this `Ginv` agrees
with `p` on `[0, ∞)`. Equal release times are combined by summing their doses.

Source: L. Almeida, J. Bellver-Arnau, Y. Privat and C. Rebelo,
*Vector-borne disease outbreak control via instant releases*, Journal of Mathematical Biology
89:63 (2024), Section 3, Proposition 1 and equations (8)–(12),
https://doi.org/10.1007/s00285-024-02159-9, for ordered release times. The source does not prove
that `G` maps `[0, 1)` onto `[0, ∞)`, that the solutions stay below `1`, or the uniqueness clause;
these, and the extension to release times in any order, are derived here. -/
public theorem tendsto_pulse_solution_of_unordered (f g : ℝ → ℝ) {n : ℕ}
    (times doses : Fin n → ℝ) (p₀ : ℝ)
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    (hg_pos : ∀ p ∈ Ico (0 : ℝ) 1, 0 < g p)
    (hf_zero : 0 ≤ f 0) (hf_one : f 1 = 0) (hg_one : g 1 = 0)
    (hp₀ : p₀ ∈ Ico (0 : ℝ) 1)
    (htimes_nonneg : ∀ i, 0 ≤ times i)
    (hdoses : ∀ i, 0 ≤ doses i)
    (pε : ℝ → ℝ → ℝ)
    (hsolutions : ∀ ε, 0 < ε → IsPulseSolution f g times doses p₀ ε (pε ε)) :
    BijOn (releaseCoordinate g) (Ico (0 : ℝ) 1) (Ici (0 : ℝ)) ∧
      ∃ Ginv p : ℝ → ℝ,
        MapsTo Ginv (Ici (0 : ℝ)) (Ico (0 : ℝ) 1) ∧
        InvOn Ginv (releaseCoordinate g) (Ico (0 : ℝ) 1) (Ici (0 : ℝ)) ∧
        IsImpulsiveSolution f g times doses p₀ Ginv p ∧
        (∀ ε, 0 < ε → ∀ t ∈ Ici (0 : ℝ), pε ε t ∈ Ico (0 : ℝ) 1) ∧
        (∀ t ∈ Ici (0 : ℝ), Tendsto (fun ε => pε ε t) (𝓝[>] (0 : ℝ)) (𝓝 (p t))) ∧
        ∀ q : ℝ → ℝ, IsImpulsiveSolution f g times doses p₀ Ginv q →
          EqOn q p (Ici (0 : ℝ)) := by
  have hbij := Impl.bijOn_releaseCoordinate hg hg_pos hg_one
  set Ginv := Function.invFunOn (releaseCoordinate g) (Ico (0 : ℝ) 1) with hGinv_def
  have hGinv : MapsTo Ginv (Ici 0) (Ico (0 : ℝ) 1) := hbij.surjOn.mapsTo_invFunOn
  have hinv : InvOn Ginv (releaseCoordinate g) (Ico (0 : ℝ) 1) (Ici 0) := hbij.invOn_invFunOn
  obtain ⟨φ, hφ⟩ := Impl.exists_flow hf hf_zero hf_one
  obtain ⟨L, hL0, hL⟩ := Impl.exists_lipschitz hf
  -- the distinct release times in increasing order
  set S : Finset ℝ := Finset.univ.image times with hS
  set m := S.card with hm
  set τ := S.orderEmbOfFin rfl with hτ
  set rel : ℕ → ℝ := fun j => if h : j < m then τ ⟨j, h⟩ else 0 with hrel_def
  have hmono : ∀ j k, j < k → k < m → rel j < rel k := fun j k hjk hk => by
    simp only [hrel_def, hjk.trans hk, hk, ↓reduceDIte]
    exact τ.strictMono (Fin.mk_lt_mk.2 hjk)
  have hrel : ∀ j < m, ∃ i, times i = rel j := fun j hj => by
    have h := S.orderEmbOfFin_mem rfl ⟨j, hj⟩
    simp only [hS, Finset.mem_image, Finset.mem_univ, true_and] at h
    simp only [hrel_def, hj, ↓reduceDIte]
    exact h
  have htimes : ∀ i, ∃ j < m, rel j = times i := fun i => by
    have hmem : times i ∈ (S : Set ℝ) :=
      Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [← Finset.range_orderEmbOfFin S rfl] at hmem
    obtain ⟨j, hj⟩ := hmem
    have hjm : (j : ℕ) < m := j.2
    exact ⟨j.1, hjm, by simp only [hrel_def, hjm, ↓reduceDIte]; exact hj⟩
  have hrel0 : ∀ j, 0 ≤ rel j := fun j => by
    by_cases hj : j < m
    · obtain ⟨i, hi⟩ := hrel j hj
      rw [← hi]
      exact htimes_nonneg i
    · simp only [hrel_def, hj, ↓reduceDIte, le_refl]
  have hG0 : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ releaseCoordinate g x :=
    fun x hx => Impl.releaseCoordinate_nonneg hg hg_pos hx
  have hamt : ∀ t, 0 ≤ releaseAmount times doses t := fun t =>
    Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hdoses i]
  refine ⟨hbij, Ginv,
    Impl.impSol φ Ginv (releaseCoordinate g) (releaseAmount times doses) m rel p₀, hGinv, hinv,
    Impl.isImpulsiveSolution_impSol hmono hrel0 hrel htimes hφ hGinv hG0 hamt hp₀,
    fun ε hε t ht => ⟨((hsolutions ε hε).1 t ht).1, Impl.pulseSol_lt_one hf hg hg_pos hf_one
      hg_one hp₀.2 hdoses hε (hsolutions ε hε) ht⟩,
    Impl.tendsto_impSol hf hg hg_pos hf_one hg_one hmono hrel0 htimes hφ hGinv hinv hdoses hp₀
      hsolutions,
    fun q hq => Impl.eqOn_impSol hf.continuousOn hL0 hL hmono hrel0 hrel htimes hφ hGinv hG0 hamt
      hp₀ hq⟩

/-- **Impulsive limit of short mosquito releases.** Let `f` and `g` be `C¹` on `[0, 1]`, with
`g > 0` on `[0, 1)`, `f(0) ≥ 0` and `f(1) = g(1) = 0`, and let `p₀ ∈ [0, 1)`. For nonnegative doses
at ordered release times `tᵢ ≥ 0`, solutions of `p' = f(p) + uε g(p)` converge pointwise as `ε → 0⁺`
to the impulsive solution.
The reciprocal-integral coordinate maps `[0, 1)` bijectively onto `[0, ∞)`; its inverse gives
`p(tᵢ⁺) = G⁻¹(G(p(tᵢ⁻)) + cᵢ)`. Between releases the equation is `p' = f(p)`.

Pointwise convergence at a pulse's starting time uses the pre-release value, since every
finite-width solution is continuous there. Equal release times are combined by summing their
doses. The integral solution formulation includes the initial condition and the state constraint
`[0, 1]`; the conclusion strengthens the latter to `[0, 1)`. Uniqueness concerns `t ≥ 0`.
The integral Gronwall estimate is supplied by
`MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral`. The hypothesis that the release times are
ordered restates the source's setting; the proof does not use it, because it sorts the release
times itself.

Source: L. Almeida, J. Bellver-Arnau, Y. Privat and C. Rebelo,
*Vector-borne disease outbreak control via instant releases*, Journal of Mathematical Biology
89:63 (2024), Section 3, Proposition 1 and equations (8)–(12),
https://doi.org/10.1007/s00285-024-02159-9. The additive-control and sterile-male examples,
and the Wolbachia coefficients and bistability threshold, provide model context. The source does not
prove that `G` maps `[0, 1)` onto `[0, ∞)`, that the solutions stay below `1`, or the uniqueness
clause. -/
public theorem tendsto_pulse_solution (f g : ℝ → ℝ) {n : ℕ}
    (times doses : Fin n → ℝ) (p₀ : ℝ)
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    (hg_pos : ∀ p ∈ Ico (0 : ℝ) 1, 0 < g p)
    (hf_zero : 0 ≤ f 0) (hf_one : f 1 = 0) (hg_one : g 1 = 0)
    (hp₀ : p₀ ∈ Ico (0 : ℝ) 1)
    (htimes_nonneg : ∀ i, 0 ≤ times i) (_htimes_ordered : Monotone times)
    (hdoses : ∀ i, 0 ≤ doses i)
    (pε : ℝ → ℝ → ℝ)
    (hsolutions : ∀ ε, 0 < ε → IsPulseSolution f g times doses p₀ ε (pε ε)) :
    BijOn (releaseCoordinate g) (Ico (0 : ℝ) 1) (Ici (0 : ℝ)) ∧
      ∃ Ginv p : ℝ → ℝ,
        MapsTo Ginv (Ici (0 : ℝ)) (Ico (0 : ℝ) 1) ∧
        InvOn Ginv (releaseCoordinate g) (Ico (0 : ℝ) 1) (Ici (0 : ℝ)) ∧
        IsImpulsiveSolution f g times doses p₀ Ginv p ∧
        (∀ ε, 0 < ε → ∀ t ∈ Ici (0 : ℝ), pε ε t ∈ Ico (0 : ℝ) 1) ∧
        (∀ t ∈ Ici (0 : ℝ), Tendsto (fun ε => pε ε t) (𝓝[>] (0 : ℝ)) (𝓝 (p t))) ∧
        ∀ q : ℝ → ℝ, IsImpulsiveSolution f g times doses p₀ Ginv q →
          EqOn q p (Ici (0 : ℝ)) :=
  tendsto_pulse_solution_of_unordered f g times doses p₀ hf hg hg_pos hf_zero hf_one hg_one hp₀
    htimes_nonneg hdoses pε hsolutions

end WantedExt.Biology.ImpulsiveMosquitoReleasesWanted
