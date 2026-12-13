/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.UrysohnsLemma

/-!
# Attainable slopes after smoothing by a compactly supported kernel

Fix a compactly supported real $C^1$ kernel $g$ on the line and an output position $x$.
As the continuous input ranges between $-1$ and $1$, the slope of its convolution ranges
between the negative and positive integrals of $|g'|$. The endpoints belong to the range
exactly when the closures of the positive and negative sets of $g'$ are disjoint.
-/

public section

open Set Filter MeasureTheory
open scoped Topology Convolution

namespace ConvolutionSlopeNorm

variable {g : ℝ → ℝ}

local notation "smooth" => (fun h g : ℝ → ℝ => convolution h g (ContinuousLinearMap.mul ℝ ℝ) volume)
local notation "slopes" => (fun (g : ℝ → ℝ) (x : ℝ) =>
  Set.range (fun h : {h : ℝ → ℝ // Continuous h ∧ ∀ t, |h t| ≤ 1} =>
    deriv (smooth (Subtype.val h) g) x))

private theorem slope {h : ℝ → ℝ} (hh : Continuous h) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (x : ℝ) :
    deriv (smooth h g) x = ∫ y, h (x - y) * deriv g y := by
  have hd := hs.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hh.locallyIntegrable (μ := volume)) hg x
  rw [hd.deriv]
  change (∫ y, h y * deriv g (x - y)) = _
  rw [← integral_sub_left_eq_self (fun y => h y * deriv g (x - y)) volume x]
  simp only [sub_sub_cancel]

private theorem intg {h : ℝ → ℝ} (hh : Continuous h) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (x : ℝ) : Integrable (fun y => h (x - y) * deriv g y) :=
  Continuous.integrable_of_hasCompactSupport
    ((hh.comp (continuous_const.sub continuous_id)).mul hg.continuous_deriv_one) hs.deriv.mul_left

private theorem approx {k : ℝ → ℝ} (hk : Continuous k) (hs : HasCompactSupport k) :
    let u (n : ℕ) (y : ℝ) := k y / (|k y| + 1 / (n + 1 : ℝ))
    (∀ n, Continuous (u n) ∧ ∀ y, |u n y| ≤ 1) ∧
      Tendsto (fun n => ∫ y, u n y * k y) atTop (𝓝 (∫ y, |k y|)) := by
  intro u
  have hu (n : ℕ) : Continuous (u n) := hk.div (hk.abs.add continuous_const)
    fun y => (add_pos_of_nonneg_of_pos (abs_nonneg _) (by positivity)).ne'
  have hb (n : ℕ) (y : ℝ) : |u n y| ≤ 1 := by
    change |k y / _| ≤ 1; rw [abs_div, abs_of_pos (by positivity : 0 < |k y| + 1 / (n + 1 : ℝ))]
    apply (div_le_one (by positivity)).mpr; linarith [show 0 < 1 / (n + 1 : ℝ) by positivity]
  refine ⟨fun n => ⟨hu n, hb n⟩, tendsto_integral_of_dominated_convergence (fun y => |k y|)
    (fun n => ((hu n).mul hk).aestronglyMeasurable) (hk.integrable_of_hasCompactSupport hs).abs
    (fun n => .of_forall fun y => ?_) (.of_forall fun y => ?_)⟩
  · rw [Real.norm_eq_abs, abs_mul]
    simpa using mul_le_mul_of_nonneg_right (hb n y) (abs_nonneg (k y))
  · by_cases he : k y = 0
    · simp [u, he]
    have h := (tendsto_const_nhds (x := k y)).div
      ((tendsto_const_nhds (x := |k y|)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (by simpa using (abs_pos.mpr he).ne')
    have eq : k y / (|k y| + 0) * k y = |k y| := by
      rw [add_zero, div_mul_eq_mul_div, div_eq_iff (abs_pos.mpr he).ne', abs_mul_abs_self]
    exact eq ▸ h.mul_const (k y)

/-- **Sharp upper bound for the slope of a convolution at a fixed point.**
Let $g:\mathbb R\to\mathbb R$ be continuously differentiable with compact support and fix
$x\in\mathbb R$. Write $(h*g)(x)=\int_{\mathbb R} h(t)g(x-t)\,dt$. Among all continuous
real inputs $h$ with $|h|\le1$, the supremum of $(h*g)'(x)$ is $\int_{\mathbb R}|g'(t)|\,dt$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Exercise
9.1.2, p. 68, asks for differentiability for a continuous input and a compactly supported
$C^1$ kernel. The sharp bound for inputs bounded by one is derived here. -/
theorem slope_supremum (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (x : ℝ) :
    IsLUB (slopes g x) (∫ t, |deriv g t|) := by
  have hk := hg.continuous_deriv_one
  have I := (hk.integrable_of_hasCompactSupport hs.deriv (μ := volume)).abs
  refine ⟨?_, ?_⟩
  · rintro _ ⟨⟨h, hh, hb⟩, rfl⟩
    change deriv (smooth h g) x ≤ _
    rw [slope hh hg hs]
    apply integral_mono (intg hh hg hs x) I; intro t
    calc h (x - t) * deriv g t ≤ |h (x - t) * deriv g t| := le_abs_self _
         _ ≤ _ := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
  · intro c hc; obtain ⟨hu, ht⟩ := approx hk hs.deriv
    apply le_of_tendsto ht; apply Eventually.of_forall; intro n
    let u := fun y => deriv g y / (|deriv g y| + 1 / (n + 1 : ℝ))
    let h := fun t => u (x - t)
    have hh : Continuous h := (hu n).1.comp (continuous_const.sub continuous_id)
    have H := hc (show deriv (smooth h g) x ∈ slopes g x from
      ⟨⟨h, hh, fun t => (hu n).2 (x - t)⟩, rfl⟩)
    rw [slope hh hg hs] at H; simpa only [h, sub_sub_cancel] using H

/-- **Pointwise equality criterion for attaining the maximal convolution slope.**
Let $g$ be a compactly supported real $C^1$ function on the line, $h$ continuous with
$|h|\le1$, and $x\in\mathbb R$. Then $(h*g)'(x)=\int_{\mathbb R}|g'|$ if and only if
$h(x-t)=1$ wherever $g'(t)>0$ and $h(x-t)=-1$ wherever $g'(t)<0$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Exercise
9.1.2, p. 68, poses the differentiability question for the convolution. The equality
criterion for the slope bound is derived here. -/
theorem equality_iff {h : ℝ → ℝ} (hh : Continuous h) (hb : ∀ t, |h t| ≤ 1)
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (x : ℝ) :
    deriv (smooth h g) x = (∫ t, |deriv g t|) ↔
      (∀ t, 0 < deriv g t → h (x - t) = 1) ∧ (∀ t, deriv g t < 0 → h (x - t) = -1) := by
  have hk := hg.continuous_deriv_one
  have hc : Continuous (fun t => h (x - t)) := hh.comp (continuous_const.sub continuous_id)
  rw [slope hh hg hs, integral_eq_iff_of_ae_le (intg hh hg hs x)
    (hk.integrable_of_hasCompactSupport hs.deriv (μ := volume)).abs (Eventually.of_forall (fun t =>
      (le_abs_self _).trans (by rw [abs_mul]; simpa using
        mul_le_mul_of_nonneg_right (hb (x - t)) (abs_nonneg (deriv g t)))))]
  constructor
  · intro he; have H := Measure.eq_of_ae_eq he (hc.mul hk) hk.abs
    constructor
    · intro t ht; have h1 := congrFun H t
      change h (x - t) * deriv g t = |deriv g t| at h1
      rw [abs_of_pos ht] at h1; exact (mul_right_cancel₀ ht.ne' (h1.trans (one_mul _).symm))
    · intro t ht; have h1 := congrFun H t
      change h (x - t) * deriv g t = |deriv g t| at h1
      rw [abs_of_neg ht] at h1; exact mul_right_cancel₀ ht.ne (h1.trans (neg_one_mul _).symm)
  · rintro ⟨hp, hn⟩; apply Eventually.of_forall; intro t
    change h (x - t) * deriv g t = |deriv g t|
    rcases lt_trichotomy (deriv g t) 0 with h | h | h
    · rw [hn t h, abs_of_neg h, neg_one_mul]
    · simp [h]
    · rw [hp t h, abs_of_pos h, one_mul]

/-- **When a continuous input attains the sharp convolution slope.**
Fix $x\in\mathbb R$ and a compactly supported real $C^1$ kernel $g$ on the line. Some
continuous $h:\mathbb R\to[-1,1]$ attains $(h*g)'(x)=\int_{\mathbb R}|g'|$ if and only if
the closures of $\{t:g'(t)>0\}$ and $\{t:g'(t)<0\}$ are disjoint.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Exercise
9.1.2, p. 68, asks for differentiability, not attainment of a bound. The disjoint-closure
criterion is derived here. -/
theorem attained_iff (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (x : ℝ) :
    (∫ t, |deriv g t|) ∈ slopes g x ↔
      Disjoint (closure {t | 0 < deriv g t}) (closure {t | deriv g t < 0}) := by
  constructor
  · rintro ⟨⟨h, hh, hb⟩, he⟩
    obtain ⟨hp, hn⟩ := (equality_iff hh hb hg hs x).mp he
    have hc : Continuous (fun t => h (x - t)) := hh.comp (continuous_const.sub continuous_id)
    have sub (r : ℝ) {S : Set ℝ} (hr : ∀ t ∈ S, h (x - t) = r) :
        closure S ⊆ {t | h (x - t) = r} := closure_minimal hr (isClosed_eq hc continuous_const)
    exact Set.disjoint_left.mpr (fun {t} ht ht' => by
      have h1 := sub 1 hp ht; have h2 := sub (-1) hn ht'; change h (x - t) = 1 at h1
      change h (x - t) = -1 at h2; linarith)
  · intro hd
    obtain ⟨u, hn, hp, hu⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
      isClosed_closure hd.symm
    let h := fun t => 2 * u (x - t) - 1
    have hc : Continuous h := by dsimp [h]; fun_prop
    have hb (t) : |h t| ≤ 1 := by
      dsimp [h]; rw [abs_le]; constructor <;> linarith [(hu (x - t)).1, (hu (x - t)).2]
    refine ⟨⟨h, hc, hb⟩, (equality_iff hc hb hg hs x).mpr ⟨?_, ?_⟩⟩
    · intro t ht; dsimp [h]; rw [sub_sub_cancel]
      have h1 : u t = 1 := hp (subset_closure ht); linarith
    · intro t ht; dsimp [h]; rw [sub_sub_cancel]
      have h0 : u t = 0 := hn (subset_closure ht); linarith

private theorem scale_mem (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) {x v c : ℝ}
    (hv : v ∈ slopes g x) (hc : |c| ≤ 1) : c * v ∈ slopes g x := by
  obtain ⟨⟨h, hh, hb⟩, he⟩ := hv
  change deriv (smooth h g) x = v at he
  have hh' : Continuous (fun t => c * h t) := continuous_const.mul hh
  refine ⟨⟨_, hh', fun t => ?_⟩, ?_⟩
  · rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (by simpa using hb t)
  · change deriv (smooth (fun t => c * h t) g) x = c * v
    rw [slope hh' hg hs, ← he, slope hh hg hs, ← integral_const_mul]; simp only [mul_assoc]

/-- **Exact interval of convolution slopes attainable at a prescribed point.**
Fix $x\in\mathbb R$ and a compactly supported real $C^1$ kernel $g$ on the line. Write
$A=\int_{\mathbb R}|g'(t)|\,dt$. A real number $v$ occurs as $(h*g)'(x)$ for a continuous
real input with $|h|\le1$ exactly when $|v|<A$, or when $|v|=A$ and the closures of the
positive and negative sets of $g'$ are disjoint.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Exercise
9.1.2, p. 68, poses the differentiability problem. The full interval of attainable slopes,
including the endpoint condition, is derived here. -/
theorem range_iff (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (x v : ℝ) :
    let A := ∫ t, |deriv g t|
    v ∈ slopes g x ↔ |v| < A ∨ |v| = A ∧
      Disjoint (closure {t | 0 < deriv g t}) (closure {t | deriv g t < 0}) := by
  intro A
  have neg {s : ℝ} (h : s ∈ slopes g x) : -s ∈ slopes g x := by
    simpa only [neg_one_mul] using scale_mem hg hs h (by norm_num : |(-1 : ℝ)| ≤ 1)
  have sym : v ∈ slopes g x ↔ |v| ∈ slopes g x := by
    rcases le_or_gt 0 v with hv | hv
    · rw [abs_of_nonneg hv]
    · rw [abs_of_neg hv]; exact ⟨neg, fun h => neg_neg v ▸ neg h⟩
  rw [sym]; constructor
  · intro h; rcases ((slope_supremum hg hs x).1 h).lt_or_eq with hlt | he
    · exact Or.inl hlt
    · exact Or.inr ⟨he, (attained_iff hg hs x).mp (he ▸ h)⟩
  · rintro (hlt | ⟨he, hd⟩)
    · obtain ⟨s, hmem, hvs, -⟩ := (slope_supremum hg hs x).exists_between hlt
      have hpos := (abs_nonneg v).trans_lt hvs
      have hb : abs (|v| / s) ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hpos.le)]
        exact (div_le_one hpos).mpr hvs.le
      simpa only [div_mul_cancel₀ _ hpos.ne'] using scale_mem hg hs hmem hb
    · rw [he]; exact (attained_iff hg hs x).mpr hd

end ConvolutionSlopeNorm
