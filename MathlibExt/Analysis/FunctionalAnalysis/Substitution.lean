/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import MathlibExt.MeasureTheory.Measure.Atomless
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Module

/-!
# Local rigidity of scalar substitution on finite-exponent Lp spaces

On a nonzero finite atomless measure space, changing an input on a small set lets us probe
any prescribed scalar value in every norm neighborhood. For pointwise substitution on real
$L^p$, the Lipschitz bounds on any one open ball are exactly the global scalar bounds.
Fréchet differentiability at even one input forces the scalar function to be affine.
No smoothness of the scalar function is assumed; the substitution is assumed to act on $L^p$.
-/

public section
noncomputable section

open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace MathlibExt.Substitution

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private abbrev Acts (F : Lp ℝ p μ → Lp ℝ p μ) (f : ℝ → ℝ) :=
  ∀ v, ∀ᵐ x ∂μ, F v x = f (v x)

omit [IsFiniteMeasure μ] [Fact (1 ≤ p)] in
private lemma bounded_part (u : Lp ℝ p μ) : ∃ M : ℝ, 0 ≤ M ∧
    0 < μ {x | ‖u x‖ ≤ M} := by
  let s (n : ℕ) := {x | ‖u x‖ ≤ (n : ℝ)}
  have cover : ⋃ n, s n = univ := eq_univ_of_forall fun x ↦
    mem_iUnion.mpr (show ∃ n : ℕ, ‖u x‖ ≤ (n : ℝ) from exists_nat_ge _)
  by_contra! bad
  have null := measure_iUnion_null_iff.mpr (fun n ↦ nonpos_iff_eq_zero.mp (bad n (by positivity)) :
    ∀ n, μ (s n) = 0)
  rw [cover] at null; exact (Measure.measure_univ_pos.mpr (NeZero.ne μ)).ne' null

omit [NeZero μ] in
private lemma small_weight (hp : p ≠ ∞) (ha : IsAtomless μ) {s : Set α} (hs : MeasurableSet s)
    (pos : 0 < μ s) {δ : ℝ} (hd : 0 < δ) : ∃ t ⊆ s, MeasurableSet t ∧
      0 < μ.real t ^ (1 / p.toReal) ∧ μ.real t ^ (1 / p.toReal) < δ := by
  have p0 := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p))) hp
  let m := min (μ.real s) ((δ/2) ^ p.toReal)
  have mpos : 0 < m := lt_min (ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)) (by positivity)
  obtain ⟨t, ts, ht, eq⟩ := isAtomless_exists_subset_measure_eq ha hs
    ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (min_le_left ..) :
      ENNReal.ofReal m ≤ μ s)
  have real_eq : μ.real t = m := by rw [measureReal_def, eq, ENNReal.toReal_ofReal mpos.le]
  refine ⟨t, ts, ht, ?_, ?_⟩ <;> rw [real_eq]
  · exact Real.rpow_pos_of_pos mpos _
  · calc _ ≤ ((δ / 2) ^ p.toReal) ^ (1 / p.toReal) :=
           Real.rpow_le_rpow mpos.le (min_le_right ..) (by positivity)
         _ = δ / 2 := by
           rw [← Real.rpow_mul (by positivity), mul_one_div_cancel p0.ne', Real.rpow_one]
         _ < δ := by linarith

private lemma patches (hp : p ≠ ∞) (ha : IsAtomless μ) (u : Lp ℝ p μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ > 0, ∃ (z e : Lp ℝ p μ), 0 < ‖e‖ ∧ ‖e‖ < δ ∧
      (∀ c : ℝ, ‖z + c • e - u‖ ≤ (M + |c|) * ‖e‖) ∧
      ∀ (F : Lp ℝ p μ → Lp ℝ p μ) (f : ℝ → ℝ), Acts F f → ∀ c d : ℝ,
        F (z + c • e) - F (z + d • e) = (f c - f d) • e := by
  classical
  obtain ⟨M, m0, pos⟩ := bounded_part u
  refine ⟨M, m0, fun δ hd ↦ ?_⟩
  obtain ⟨s, sub, hs, hpos, hsmall⟩ := small_weight hp ha
    (measurableSet_le (Lp.stronglyMeasurable u).measurable.norm measurable_const) pos hd
  let e : Lp ℝ p μ := indicatorConstLp p hs (measure_ne_top μ s) 1
  have outside := (Lp.memLp u).indicator hs.compl.nullMeasurableSet
  let z : Lp ℝ p μ := outside.toLp _
  have ne : ‖e‖ = μ.real s ^ (1 / p.toReal) := by
    simp [e, norm_indicatorConstLp (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p))) hp]
  have eval (c : ℝ) : ∀ᵐ x ∂μ, (z + c • e) x = if x ∈ s then c else u x := by
    filter_upwards [Lp.coeFn_add z (c • e), Lp.coeFn_smul c e,
      outside.coeFn_toLp,
      (indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := measure_ne_top μ s) (c := (1:ℝ)))]
      with x hadd hsm hz he
    change (z + c • e) x = z x + (c • e) x at hadd
    change (c • e) x = c * e x at hsm
    change z x = sᶜ.indicator (fun y ↦ u y) x at hz
    change e x = s.indicator (fun _ ↦ (1:ℝ)) x at he
    rw [hadd, hsm, hz, he]; by_cases hx : x ∈ s <;> simp [hx]
  refine ⟨z, e, ne ▸ hpos, ne ▸ hsmall, fun c ↦ ?_, fun F f hf c d ↦ ?_⟩
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [eval c, Lp.coeFn_sub (z + c • e) u,
      (indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := measure_ne_top μ s) (c := (1:ℝ)))]
      with x hv hsub he
    change (z + c • e - u) x = (z + c • e) x - u x at hsub
    change e x = s.indicator (fun _ ↦ (1:ℝ)) x at he
    rw [hsub, hv, he]
    by_cases hx : x ∈ s
    · have h₁ := norm_sub_le c (u x)
      have h₂ : ‖u x‖ ≤ M := sub hx
      simp only [Real.norm_eq_abs] at h₁ h₂
      simp [hx]; linarith
    · simp [hx]
  · apply Lp.ext
    filter_upwards [hf (z + c • e), hf (z + d • e), eval c, eval d,
      Lp.coeFn_sub (F (z + c • e)) (F (z + d • e)), Lp.coeFn_smul (f c - f d) e,
      (indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := measure_ne_top μ s) (c := (1:ℝ)))]
      with x hc hd ec ed hsub hsm he
    change (F _ - F _) x = F (z + c • e) x - F (z + d • e) x at hsub
    change ((f c - f d) • e) x = (f c - f d) * e x at hsm
    rw [hsub, hsm, hc, hd, ec, ed, he]; by_cases hx : x ∈ s <;> simp [hx]

/-- **A Lipschitz estimate on one ball detects every scalar slope.**
On a nonzero finite atomless measure space let $1\le p<\infty$ and let $F$ act on real $L^p$
by pointwise substitution of a function $f$. For any center and any positive radius, $F$ is
$K$-Lipschitz on that ball if and only if $f$ is $K$-Lipschitz on the whole real line.

Source: proved here. -/
theorem ball_lipschitz_iff (hp : p ≠ ∞) (ha : IsAtomless μ) (F : Lp ℝ p μ → Lp ℝ p μ)
    (f : ℝ → ℝ) (acts : ∀ v, ∀ᵐ x ∂μ, F v x = f (v x)) (u : Lp ℝ p μ) {r : ℝ} (hr : 0 < r)
    (K : ℝ≥0) : LipschitzOnWith K F (ball u r) ↔ LipschitzWith K f := by
  constructor
  · intro lip; apply LipschitzWith.of_dist_le_mul; intro c d
    obtain ⟨M, hM, patch⟩ := patches hp ha u
    let C := M + |c| + |d| + 1
    have hC : 0 < C := by dsimp [C]; positivity
    obtain ⟨z, e, he, small, close, val⟩ := patch (r/C) (div_pos hr hC)
    have room : C * ‖e‖ < r := by linarith [(lt_div_iff₀ hC).mp small]
    have inside (a : ℝ) (ha : M + |a| ≤ C) : z + a • e ∈ ball u r := by
      rw [mem_ball, dist_eq_norm]
      exact (close a).trans_lt ((mul_le_mul_of_nonneg_right ha he.le).trans_lt room)
    have b := lip.dist_le_mul _ (inside c (by dsimp [C]; linarith [abs_nonneg d])) _
      (inside d (by dsimp [C]; linarith [abs_nonneg c]))
    rw [dist_eq_norm, val F f acts, dist_eq_norm,
      show z + c • e - (z + d • e) = (c-d) • e by module, norm_smul, norm_smul] at b
    rw [Real.dist_eq, Real.dist_eq]; exact le_of_mul_le_mul_right (by simpa [mul_assoc] using b) he
  · intro h; apply LipschitzOnWith.of_dist_le_mul; intro v _ w _
    rw [dist_eq_norm, dist_eq_norm]; apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [acts v, acts w, Lp.coeFn_sub (F v) (F w), Lp.coeFn_sub v w] with x hv hw ht hs
    simpa only [ht, hs, Pi.sub_apply, hv, hw, ← dist_eq_norm] using h.dist_le_mul (v x) (w x)

/-- **Fréchet differentiability at one input forces an affine substitution.**
On a nonzero finite atomless measure space take real $L^p$ with $1\le p<\infty$. Suppose $F$
sends every input $v$ to $f\circ v$ almost everywhere. It is Fréchet differentiable at a given
input exactly when $f(t)=a t+b$ on the entire real line for some real $a,b$. No scalar
regularity is assumed. In the affine case $F$ has derivative $a$ times the identity everywhere.

Source: proved here. -/
theorem differentiableAt_iff_affine (hp : p ≠ ∞) (ha : IsAtomless μ)
    (F : Lp ℝ p μ → Lp ℝ p μ) (f : ℝ → ℝ) (acts : ∀ v, ∀ᵐ x ∂μ, F v x = f (v x))
    (u : Lp ℝ p μ) : DifferentiableAt ℝ F u ↔ ∃ a b : ℝ, ∀ t, f t = a*t+b := by
  constructor
  · intro h; obtain ⟨M, hM, patch⟩ := patches hp ha u
    let A := fderiv ℝ F u
    refine ⟨f 1 - f 0, f 0, fun t ↦ ?_⟩
    let C := M + |t| + 2
    let B := C * (2 + 2*|t|)
    have hC : 0 < C := by dsimp [C]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    apply eq_of_abs_sub_le_all; intro ε hε
    obtain ⟨r, hr, err⟩ := Metric.eventually_nhds_iff.mp
      (h.hasFDerivAt.isLittleO.def (div_pos hε hB))
    obtain ⟨z, e, he, hs, close, val⟩ := patch (r/C) (div_pos hr hC)
    let V (c : ℝ) := z + c • e
    let R (c : ℝ) := F (V c) - F u - A (V c - u)
    have bound (c : ℝ) (hc : M + |c| ≤ C) : ‖R c‖ ≤ ε/B * (C * ‖e‖) := by
      have le := (close c).trans (mul_le_mul_of_nonneg_right hc he.le)
      have lt : dist (V c) u < r := by rw [dist_eq_norm]; linarith [(lt_div_iff₀ hC).mp hs]
      exact (err lt).trans (mul_le_mul_of_nonneg_left le (div_nonneg hε.le hB.le))
    have bt := bound t (by dsimp [C]; linarith)
    have bo := bound 1 (by dsimp [C]; simp; linarith [abs_nonneg t])
    have bz := bound 0 (by dsimp [C]; simp; linarith [abs_nonneg t])
    have eqR (c : ℝ) : R c - R 0 = (f c - f 0) • e - c • A e := by
      have vv := val F f acts c 0
      have vdiff : (V c - u) - (V 0 - u) = c • e := by dsimp [V]; module
      have ad := congrArg A vdiff; rw [map_sub, map_smul] at ad
      dsimp only [R]; change F (V c) - F (V 0) = _ at vv; rw [← ad, ← vv]; abel
    have eqD : (f t - ((f 1 - f 0)*t + f 0)) • e = (R t - R 0) - t • (R 1 - R 0) := by
      rw [eqR, eqR]; module
    have bd := norm_sub_le (R t - R 0) (t • (R 1 - R 0))
    rw [← eqD, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at bd
    have habs : |f t - ((f 1 - f 0)*t + f 0)| * ‖e‖ ≤ ε * ‖e‖ := by
      calc _ ≤ (ε/B * (C * ‖e‖) + ε/B * (C * ‖e‖)) + |t| *
              (ε/B * (C * ‖e‖) + ε/B * (C * ‖e‖)) := bd.trans (add_le_add
                ((norm_sub_le ..).trans (add_le_add bt bz))
                (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add bo bz))
                  (abs_nonneg _)))
           _ = ε * ‖e‖ := by dsimp only [B]; field_simp; ring
    exact le_of_mul_le_mul_right habs he
  · rintro ⟨a, b, eq⟩
    have formula : F = fun v ↦ a • v + Lp.const p μ b := by
      funext v; apply Lp.ext
      filter_upwards [acts v, Lp.coeFn_add (a • v) (Lp.const p μ b), Lp.coeFn_smul a v,
        Lp.coeFn_const p μ b] with x hv hadd hsm hc
      rw [hv, eq, hadd]; change _ = (a • v) x + (Lp.const p μ b) x; rw [hsm, hc]; rfl
    rw [formula]; fun_prop

end MathlibExt.Substitution
