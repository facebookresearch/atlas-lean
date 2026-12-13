/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# First-order response of a compact maximum and the complex uniform norm

For a continuous real function on a nonempty compact space, the right-hand response of its
maximum to an additive perturbation is the largest perturbation value at a maximizer. Testing
complex values against unit phases gives the corresponding formula for the uniform norm.
-/

public section

open Set Filter Complex Metric
open scoped Topology ComplexConjugate

namespace MathlibExt.PeakResponse

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]

private lemma max_response {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) {m d : ℝ}
    (mf : IsGreatest (range f) m) (dg : IsGreatest (g '' {x | f x = m}) d) :
    Tendsto (fun t : ℝ ↦ (sSup (range (fun x ↦ f x + t*g x))-m)/t) (𝓝[>] 0) (𝓝 d) := by
  obtain ⟨z, fz, gz⟩ := dg.1
  have lo (x : X) (hx : f x = m) : g x ≤ d := dg.2 ⟨x,hx,rfl⟩
  apply Metric.tendsto_nhds.mpr; intro ε he
  let c := d+ε/2
  let S := {x | c ≤ g x}
  have gap : ∃ δ > (0:ℝ), ∀ x ∈ S, f x ≤ m-δ := by
    rcases S.eq_empty_or_nonempty with h | ne
    · exact ⟨1,zero_lt_one,by simp [h]⟩
    obtain ⟨y,hy,top⟩ := (isClosed_le continuous_const hg).isCompact.exists_isMaxOn ne
      hf.continuousOn
    have hfm := mf.2 (mem_range_self y)
    have strict : f y < m := by
      apply lt_of_le_of_ne hfm; intro eq
      have hcy : c ≤ g y := hy
      dsimp [c] at hcy; linarith [lo y eq]
    exact ⟨m-f y, sub_pos.mpr strict, fun x hx ↦ by simpa using isMaxOn_iff.mp top x hx⟩
  obtain ⟨δ, hd, hgap⟩ := gap
  obtain ⟨B,hB⟩ := (isCompact_range hg).bddAbove
  let K := |B|+|d|+1
  have hk : 0 < K := by dsimp [K]; positivity
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [pos, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hd hk))] with t ht hsmall
  let A := fun x ↦ f x + t*g x
  have ma := (isCompact_range (hf.add (hg.const_mul t))).isGreatest_sSup (range_nonempty _)
  obtain ⟨x,xeq⟩ := ma.1
  change dist ((sSup (range A)-m)/t) d < ε
  have bot : d ≤ (sSup (range A)-m)/t := by
    apply (le_div_iff₀ ht).mpr
    have H := ma.2 (mem_range_self z); change f z+t*g z ≤ sSup (range A) at H
    change f z = m at fz; rw [fz,gz] at H; linarith
  have top : (sSup (range A)-m)/t ≤ c := by
    apply (div_le_iff₀ ht).mpr
    change A x = sSup (range A) at xeq; rw [← xeq]; dsimp [A]
    by_cases hx : x ∈ S
    · have H := (lt_div_iff₀ hk).mp hsmall
      have H' : g x-d ≤ K := by
        dsimp [K]; linarith [hB (mem_range_self x), le_abs_self B, neg_le_abs d]
      have J := mul_le_mul_of_nonneg_left H' ht.le
      have hc : d ≤ c := by dsimp [c]; linarith
      nlinarith [hgap x hx, mul_le_mul_of_nonneg_right hc ht.le]
    · have hgc := (not_le.mp (show ¬ c ≤ g x from hx)).le
      nlinarith [mf.2 (mem_range_self x), mul_le_mul_of_nonneg_left hgc ht.le]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr bot)]; dsimp [c] at top; linarith

/-- **The right derivative of a compact maximum is the largest perturbation at a maximizer.**
Let $f,g$ be continuous real functions on a nonempty compact topological space and $m=\max f$.
The quotient $(\max_x(f(x)+tg(x))-m)/t$ tends to $d$ as $t\downarrow0$ if and only if
$d=\max\{g(x):f(x)=m\}$. Multiple maximizers are allowed.

Source: proved here. -/
theorem maximum_right_iff {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (d : ℝ) :
    let m := sSup (range f)
    Tendsto (fun t : ℝ ↦ (sSup (range (fun x ↦ f x+t*g x))-m)/t) (𝓝[>] 0) (𝓝 d) ↔
      IsGreatest (g '' {x | f x = m}) d := by
  have mf := (isCompact_range hf).isGreatest_sSup (range_nonempty _)
  obtain ⟨x,hx⟩ := mf.1
  have ne : ({x | f x = sSup (range f)} : Set X).Nonempty := ⟨x,hx⟩
  have G := ((isClosed_eq hf continuous_const).isCompact.image hg).isGreatest_sSup (ne.image g)
  exact ⟨fun H ↦ (tendsto_nhds_unique (max_response hf hg mf G) H) ▸ G, max_response hf hg mf⟩

private noncomputable abbrev Phase := sphere (0 : ℂ) 1
private noncomputable def probe (f : C(X, ℂ)) (p : X × Phase) := (f p.1 * conj (p.2 : ℂ)).re

omit [CompactSpace X] [Nonempty X] in
private lemma probe_cont (f : C(X, ℂ)) : Continuous (probe f) := by unfold probe; fun_prop

private lemma probe_max (f : C(X, ℂ)) : IsGreatest (range (probe f)) ‖f‖ := by
  have peak := (isCompact_range f.continuous.norm).sSup_mem (range_nonempty _)
  obtain ⟨x, hx⟩ := peak
  change ‖f x‖ = ⨆ y, ‖f y‖ at hx
  rw [← f.norm_eq_iSup_norm] at hx
  constructor
  · by_cases zero : f x = 0
    · refine ⟨(x, ⟨1, by simp⟩), ?_⟩; simpa [probe,zero] using hx
    let w : ℂ := f x / (‖f x‖ : ℝ)
    have pos := norm_pos_iff.mpr zero
    have normw : ‖w‖ = 1 := by simp [w, pos.ne']
    refine ⟨(x,⟨w,mem_sphere_zero_iff_norm.mpr normw⟩), ?_⟩
    change (f x * conj w).re = ‖f‖
    have H : f x * conj w = (‖f x‖ : ℝ) := by
      dsimp [w]; rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]; push_cast; field_simp
    rw [H,Complex.ofReal_re,hx]
  · rintro _ ⟨⟨x,w⟩,rfl⟩
    have hw := mem_sphere_zero_iff_norm.mp w.2
    apply (Complex.re_le_norm _).trans
    simpa only [norm_mul, Complex.norm_conj, hw, mul_one] using (f.norm_coe_le_norm x)

/-- **The complex uniform norm responds to a direction through its norming phases.**
Let $f,g:X\to\mathbb C$ be continuous on a nonempty compact space. Among the pairs $(x,z)$
with $|z|=1$ and $\operatorname{Re}(f(x)\bar z)=\|f\|_\infty$, take the largest value of
$\operatorname{Re}(g(x)\bar z)$. This is exactly the right derivative of $\|f+tg\|_\infty$
at zero, including when $f=0$.

Source: proved here. -/
theorem norm_right_iff (f g : C(X, ℂ)) (d : ℝ) :
    Tendsto (fun t : ℝ ↦ (‖f+t • g‖-‖f‖)/t) (𝓝[>] 0) (𝓝 d) ↔
      IsGreatest {y : ℝ | ∃ x : X, ∃ z : ℂ, ‖z‖ = 1 ∧ (f x * conj z).re = ‖f‖ ∧
        (g x * conj z).re = y} d := by
  let : Nonempty Phase := ⟨⟨1, by simp⟩⟩
  have add (t : ℝ) : (fun p ↦ probe f p+t*probe g p) = probe (f+t • g) := by
    funext p; simp only [probe, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      Complex.real_smul, add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul]
  have H := maximum_right_iff (probe_cont f) (probe_cont g) d
  dsimp only at H; simp_rw [add] at H; simp only [(probe_max _).csSup_eq] at H
  convert H using 2
  ext y; constructor
  · rintro ⟨x,z,hz,eq,rfl⟩; exact ⟨(x,⟨z,mem_sphere_zero_iff_norm.mpr hz⟩),eq,rfl⟩
  · rintro ⟨⟨x,z⟩,eq,rfl⟩; exact ⟨x,z,mem_sphere_zero_iff_norm.mp z.2,eq,rfl⟩

private noncomputable abbrev quotNorm (f g : C(X, ℂ)) (t : ℝ) := (‖f+t • g‖-‖f‖)/t

/-- **The right-hand uniform-norm response persists under uniformly moving directions.**
On a nonempty compact space, let $f,g$ be continuous complex functions and let $d$ be the
maximum of $\operatorname{Re}(g(x)\bar z)$ over unit phases attaining $\|f\|_\infty$ at $x$.
If $t_n>0$ tends to zero and $g_n$ tends uniformly to $g$, then
$(\|f+t_ng_n\|_\infty-\|f\|_\infty)/t_n\to d$.

Source: proved here. -/
theorem norm_response_moving (f g : C(X, ℂ)) {d : ℝ}
    (hd : IsGreatest {y : ℝ | ∃ x : X, ∃ z : ℂ, ‖z‖ = 1 ∧ (f x * conj z).re = ‖f‖ ∧
      (g x * conj z).re = y} d) {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (hz : Tendsto t atTop (𝓝 0))
    {v : ℕ → C(X, ℂ)} (hv : Tendsto v atTop (𝓝 g)) :
    Tendsto (fun n ↦ (‖f+t n • v n‖-‖f‖)/t n) atTop (𝓝 d) := by
  have right := ((norm_right_iff f g d).mpr hd).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hz, Filter.Eventually.of_forall ht⟩)
  apply right.congr_dist
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (.of_forall fun n ↦ ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp hv)
  change dist (quotNorm f g (t n)) (quotNorm f (v n) (t n)) ≤ ‖v n-g‖
  rw [Real.dist_eq, quotNorm, quotNorm, ← sub_div, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos (ht n), div_le_iff₀ (ht n)]
  apply (abs_norm_sub_norm_le ..).trans
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (ht n).le,
    norm_sub_rev, mul_comm]

private lemma neg_cross : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) := by
  have below : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, below.mono fun _ ht ↦ neg_pos.mpr ht⟩
  simpa only [neg_zero] using ((continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds)

/-- **A two-sided uniform-norm derivative exists when all norming phases give the same slope.**
For continuous complex functions $f,g$ on a nonempty compact space, the real function
$t\mapsto\|f+tg\|_\infty$ has derivative $d$ at zero if and only if
$\operatorname{Re}(g(x)\bar z)=d$ whenever $|z|=1$ and
$\operatorname{Re}(f(x)\bar z)=\|f\|_\infty$.

Source: proved here. -/
theorem norm_deriv_iff (f g : C(X, ℂ)) (d : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ‖f+t • g‖) d 0 ↔
      ∀ x : X, ∀ z : ℂ, ‖z‖ = 1 → (f x * conj z).re = ‖f‖ → (g x * conj z).re = d := by
  have sides : HasDerivAt (fun t : ℝ ↦ ‖f+t • g‖) d 0 ↔
      Tendsto (quotNorm f g) (𝓝[<] 0) (𝓝 d) ∧ Tendsto (quotNorm f g) (𝓝[>] 0) (𝓝 d) := by
    rw [hasDerivAt_iff_tendsto_slope_zero, ← nhdsLT_sup_nhdsGT, tendsto_sup]
    unfold quotNorm; simp only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul]
  have opposite (v : C(X, ℂ)) (t : ℝ) : quotNorm f (-v) (-t) = -quotNorm f v t := by
    simp [quotNorm, neg_smul, smul_neg, div_neg]
  have flip : Tendsto (quotNorm f g) (𝓝[<] 0) (𝓝 d) ↔
      Tendsto (quotNorm f (-g)) (𝓝[>] 0) (𝓝 (-d)) := by
    constructor
    · intro h
      have rev : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝[<] 0) := by
        have above : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, above.mono fun _ ht ↦ neg_neg_of_pos ht⟩
        simpa only [neg_zero] using ((continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds)
      exact (h.neg.comp rev).congr fun t ↦ by simpa using (opposite g (-t)).symm
    · intro h; have H := h.neg.comp neg_cross
      simpa only [Function.comp_def, opposite, neg_neg] using H
  rw [sides, flip, norm_right_iff, norm_right_iff]
  constructor
  · rintro ⟨lo,hi⟩ x z hz hpeak
    have A := hi.2 ⟨x,z,hz,hpeak,rfl⟩
    have B := lo.2 ⟨x,z,hz,hpeak,rfl⟩; simp only [ContinuousMap.neg_apply, neg_mul, neg_re] at B
    exact le_antisymm A (neg_le_neg_iff.mp B)
  · intro H
    obtain ⟨⟨x,z⟩, he⟩ := (probe_max f).1
    have hz := mem_sphere_zero_iff_norm.mp z.2
    have val := H x z hz he
    constructor
    · refine ⟨⟨x,z,hz,he,by simp [val]⟩, ?_⟩
      rintro y ⟨w,v,hv,hw,rfl⟩; simp [H w v hv hw]
    · exact ⟨⟨x,z,hz,he,val⟩, fun y ⟨w,v,hv,hw,e⟩ ↦ (e.symm.trans (H w v hv hw)).le⟩

end MathlibExt.PeakResponse
