/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ViscositySolution.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Comparison for time-dependent Hamilton–Jacobi equations with periodic space variable

The comparison principle for `∂ₜu = H(x, ∂ₓu)` on the strip `(0, T) × ℝ`, for
sub- and supersolutions that are continuous on `[0, T] × ℝ`, `1`-periodic in space, with the
subsolution Lipschitz in space, under a Lipschitz condition of `H` in `x` uniform on bounded
gradients.
-/

@[expose] public section

namespace MathlibExt.Analysis.ViscositySolution

open Set Filter Topology

/-- **The time-dependent Hamilton–Jacobi operator.** The operator
`D ↦ D (1, 0) - H z.2 (D (0, 1))` of the time-dependent equation `∂ₜu - H(x, ∂ₓu) = 0` on
`ℝ × ℝ` (time, space), at the point `z = (t, x)`; its second argument, the value of the
unknown at `z`, is not used.

Source: derived here. -/
def timeOp (H : ℝ → ℝ → ℝ) : ℝ × ℝ → ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) → ℝ :=
  fun z _ D => D (1, 0) - H z.2 (D (0, 1))

namespace PeriodicTimeComparison

-- The tangent-parabola majorant of the penalty `η / (A - s)` near `s = 0`.
theorem penalty_le (η A s : ℝ) (hη : 0 ≤ η) (hA : 0 < A) (hs : |s| ≤ A / 2) :
    η / (A - s) ≤ η / A + η / A ^ 2 * s + 2 * η / A ^ 3 * s ^ 2 := by
  have hAs : A / 2 ≤ A - s := by linarith [le_abs_self s]
  have hAs' : 0 < A - s := by linarith
  have key : η / (A - s) - (η / A + η / A ^ 2 * s) = η * s ^ 2 / (A ^ 2 * (A - s)) := by
    field_simp
    ring
  have h2 : η * s ^ 2 / (A ^ 2 * (A - s)) ≤ 2 * η / A ^ 3 * s ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * η / A ^ 3 * s ^ 2 * (A ^ 2 * (A - s)) = 2 * η * s ^ 2 * ((A - s) / A) := by
      field_simp
    rw [this]
    have hq : 1 / 2 ≤ (A - s) / A := by
      rw [le_div_iff₀ hA]; linarith
    nlinarith [sq_nonneg s, mul_nonneg hη (sq_nonneg s)]
  linarith

-- The quadratic test functions of the doubling argument.
def testFn (c e y₀ s₀ α K t₁ : ℝ) (z : ℝ × ℝ) : ℝ :=
  c + e * ((z.2 - y₀) ^ 2 + (z.1 - s₀) ^ 2) + α * (z.1 - t₁) + K * (z.1 - t₁) ^ 2

theorem hasFDerivAt_testFn (c e y₀ s₀ α K t₁ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (testFn c e y₀ s₀ α K t₁)
      ((e * (2 * (p.2 - y₀))) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (e * (2 * (p.1 - s₀)) + α + K * (2 * (p.1 - t₁))) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hy := (h2.sub_const y₀).pow 2
  have hs := (h1.sub_const s₀).pow 2
  have ht := (h1.sub_const t₁).pow 2
  have ht1 := h1.sub_const t₁
  have hsum := (((hy.add hs).const_mul e).add (ht1.const_mul α)).add (ht.const_mul K)
  have hall := hsum.const_add c
  convert hall using 1
  · funext z; simp only [testFn, Pi.add_apply]; ring
  · ext <;> simp

theorem contDiff_testFn (c e y₀ s₀ α K t₁ : ℝ) : ContDiff ℝ 1 (testFn c e y₀ s₀ α K t₁) := by
  unfold testFn
  fun_prop

theorem fderiv_testFn_fst (c e y₀ s₀ α K t₁ : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (testFn c e y₀ s₀ α K t₁) p (1, 0) =
      e * (2 * (p.1 - s₀)) + α + K * (2 * (p.1 - t₁)) := by
  rw [(hasFDerivAt_testFn c e y₀ s₀ α K t₁ p).fderiv]
  simp

theorem fderiv_testFn_snd (c e y₀ s₀ α K t₁ : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (testFn c e y₀ s₀ α K t₁) p (0, 1) = e * (2 * (p.2 - y₀)) := by
  rw [(hasFDerivAt_testFn c e y₀ s₀ α K t₁ p).fderiv]
  simp

-- The doubled functional of the comparison argument.
noncomputable def doubled (u v : ℝ × ℝ → ℝ) (ε η T₁ : ℝ) (z w : ℝ × ℝ) : ℝ :=
  u z - v w - ((z.2 - w.2) ^ 2 + (z.1 - w.1) ^ 2) / (2 * ε) - η / (T₁ - z.1) - η / (T₁ - w.1)

-- **The two viscosity tests at an interior maximum of the doubled functional.**
theorem core {T T₁ ε η : ℝ} (H : ℝ → ℝ → ℝ) {u v : ℝ × ℝ → ℝ} (hT₁ : T₁ ≤ T)
    (hε : 0 < ε) (hη : 0 ≤ η)
    (hsub : IsViscositySubsolution (timeOp H) {z | z.1 ∈ Ioo 0 T} u)
    (hsup : IsViscositySupersolution (timeOp H) {z | z.1 ∈ Ioo 0 T} v)
    {zh wh : ℝ × ℝ} (hz : zh.1 ∈ Ioo 0 T₁) (hw : wh.1 ∈ Ioo 0 T₁)
    (hmax : ∀ z w : ℝ × ℝ, z.1 ∈ Ico 0 T₁ → w.1 ∈ Ico 0 T₁ →
      doubled u v ε η T₁ z w ≤ doubled u v ε η T₁ zh wh) :
    η / (T₁ - zh.1) ^ 2 + η / (T₁ - wh.1) ^ 2 ≤
      H zh.2 ((zh.2 - wh.2) / ε) - H wh.2 ((zh.2 - wh.2) / ε) := by
  set A := T₁ - zh.1 with hA_def
  set B := T₁ - wh.1 with hB_def
  have hA : 0 < A := by simp only [hA_def]; linarith [hz.2]
  have hB : 0 < B := by simp only [hB_def]; linarith [hw.2]
  set e := 1 / (2 * ε) with he
  -- The subsolution test at `zh`.
  set φ := testFn (v wh + η / B + η / A) e wh.2 wh.1 (η / A ^ 2) (2 * η / A ^ 3) zh.1 with hφ
  have hφz : u zh - φ zh = doubled u v ε η T₁ zh wh := by
    simp only [hφ, testFn, doubled, he]; ring
  have hlocmax : IsLocalMaxOn (fun z => u z - φ z) {z : ℝ × ℝ | z.1 ∈ Ioo 0 T} zh := by
    have hopen : IsOpen {z : ℝ × ℝ | |z.1 - zh.1| < A / 2} :=
      isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
    have hmem : {z : ℝ × ℝ | |z.1 - zh.1| < A / 2} ∈ 𝓝 zh :=
      hopen.mem_nhds (by simp only [Set.mem_ofPred_eq, sub_self, abs_zero]; positivity)
    filter_upwards [inter_mem_nhdsWithin _ hmem] with z hzz
    obtain ⟨hzΩ, hzn⟩ := hzz
    simp only [Set.mem_ofPred_eq] at hzΩ hzn
    have hzD : z.1 ∈ Ico 0 T₁ := by
      constructor
      · exact hzΩ.1.le
      · have := (abs_lt.mp hzn).2; linarith
    have hpen := PeriodicTimeComparison.penalty_le η A (z.1 - zh.1) hη hA hzn.le
    have hAs : A - (z.1 - zh.1) = T₁ - z.1 := by simp only [hA_def]; ring
    rw [hAs] at hpen
    have h1 := hmax z wh hzD ⟨hw.1.le, hw.2⟩
    rw [hφz]
    have : u z - φ z ≤ doubled u v ε η T₁ z wh := by
      simp only [hφ, testFn, doubled, he]
      rw [div_eq_mul_one_div ((z.2 - wh.2) ^ 2 + (z.1 - wh.1) ^ 2) (2 * ε)]
      nlinarith [hpen]
    linarith
  have hzΩ : zh ∈ {z : ℝ × ℝ | z.1 ∈ Ioo 0 T} := ⟨hz.1, hz.2.trans_le hT₁⟩
  have hsubz := hsub.2 zh hzΩ φ (contDiff_testFn _ _ _ _ _ _ _) hlocmax
  simp only [timeOp, hφ, fderiv_testFn_fst, fderiv_testFn_snd] at hsubz
  -- The supersolution test at `wh`.
  set ψ := testFn (u zh - η / A - η / B) (-e) zh.2 zh.1 (-(η / B ^ 2)) (-(2 * η / B ^ 3)) wh.1
    with hψ
  have hψw : v wh - ψ wh = - doubled u v ε η T₁ zh wh := by
    simp only [hψ, testFn, doubled, he]; ring
  have hlocmin : IsLocalMinOn (fun w => v w - ψ w) {z : ℝ × ℝ | z.1 ∈ Ioo 0 T} wh := by
    have hopen : IsOpen {z : ℝ × ℝ | |z.1 - wh.1| < B / 2} :=
      isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
    have hmem : {z : ℝ × ℝ | |z.1 - wh.1| < B / 2} ∈ 𝓝 wh :=
      hopen.mem_nhds (by simp only [Set.mem_ofPred_eq, sub_self, abs_zero]; positivity)
    filter_upwards [inter_mem_nhdsWithin _ hmem] with w hww
    obtain ⟨hwΩ, hwn⟩ := hww
    simp only [Set.mem_ofPred_eq] at hwΩ hwn
    have hwD : w.1 ∈ Ico 0 T₁ := by
      constructor
      · exact hwΩ.1.le
      · have := (abs_lt.mp hwn).2; linarith
    have hpen := PeriodicTimeComparison.penalty_le η B (w.1 - wh.1) hη hB hwn.le
    have hBs : B - (w.1 - wh.1) = T₁ - w.1 := by simp only [hB_def]; ring
    rw [hBs] at hpen
    have h1 := hmax zh w ⟨hz.1.le, hz.2⟩ hwD
    rw [hψw]
    have : - doubled u v ε η T₁ zh w ≤ v w - ψ w := by
      simp only [hψ, testFn, doubled, he]
      rw [div_eq_mul_one_div ((zh.2 - w.2) ^ 2 + (zh.1 - w.1) ^ 2) (2 * ε)]
      have hsq1 : (zh.2 - w.2) ^ 2 = (w.2 - zh.2) ^ 2 := by ring
      have hsq2 : (zh.1 - w.1) ^ 2 = (w.1 - zh.1) ^ 2 := by ring
      rw [hsq1, hsq2]
      nlinarith [hpen]
    linarith
  have hwΩ : wh ∈ {z : ℝ × ℝ | z.1 ∈ Ioo 0 T} := ⟨hw.1, hw.2.trans_le hT₁⟩
  have hsupw := hsup.2 wh hwΩ ψ (contDiff_testFn _ _ _ _ _ _ _) hlocmin
  simp only [timeOp, hψ, fderiv_testFn_fst, fderiv_testFn_snd] at hsupw
  have hq1 : e * (2 * (zh.2 - wh.2)) = (zh.2 - wh.2) / ε := by
    rw [he]; field_simp
  have hq2 : -e * (2 * (wh.2 - zh.2)) = (zh.2 - wh.2) / ε := by
    rw [he]; field_simp; ring
  rw [hq1] at hsubz
  rw [hq2] at hsupw
  nlinarith [hsubz, hsupw]

-- Integer shifts in space of a `1`-periodic function of `(t, x)`.
theorem shift_int {f : ℝ × ℝ → ℝ} (hf : ∀ t x, f (t, x + 1) = f (t, x)) (t x : ℝ) (n : ℤ) :
    f (t, x + n) = f (t, x) := by
  have hper : Function.Periodic (fun y => f (t, y)) 1 := fun y => hf t y
  simpa using hper.int_mul n x

-- A function continuous on `[0, T] × ℝ` and `1`-periodic in space is bounded there.
theorem exists_bound {T : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T ×ˢ univ))
    (hper : ∀ t x, f (t, x + 1) = f (t, x)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ × ℝ, z.1 ∈ Icc 0 T → |f z| ≤ M := by
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hf.mono (prod_mono subset_rfl (subset_univ _)))
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  have h := shift_int hper z.1 (Int.fract z.2) ⌊z.2⌋
  rw [Int.fract_add_floor] at h
  have hmem : (z.1, Int.fract z.2) ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hz, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have := hC _ hmem
  rw [Real.norm_eq_abs] at this
  calc |f z| = |f (z.1, Int.fract z.2)| := by rw [← h]
    _ ≤ max C 0 := this.trans (le_max_left _ _)

-- A function continuous on `[0, T] × ℝ` and `1`-periodic in space is uniformly continuous
-- there.
theorem uniform {T : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T ×ˢ univ))
    (hper : ∀ t x, f (t, x + 1) = f (t, x)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ z w : ℝ × ℝ, z.1 ∈ Icc 0 T → w.1 ∈ Icc 0 T →
      |z.1 - w.1| < θ → |z.2 - w.2| < θ → |f z - f w| < γ := by
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (-1 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  have hU := hK.uniformContinuousOn_of_continuous
    (hf.mono (prod_mono subset_rfl (subset_univ _)))
  obtain ⟨δ, hδ, hδU⟩ := Metric.uniformContinuousOn_iff.1 hU γ hγ
  refine ⟨min δ 1, lt_min hδ one_pos, fun z w hz hw ht hx => ?_⟩
  set n := ⌊z.2⌋
  have hz' := shift_int hper z.1 z.2 (-n)
  have hw' := shift_int hper w.1 w.2 (-n)
  have hzK : (z.1, z.2 + ((-n : ℤ) : ℝ)) ∈ Icc (0 : ℝ) T ×ˢ Icc (-1 : ℝ) 2 := by
    refine ⟨hz, ?_, ?_⟩ <;> push_cast <;>
      linarith [Int.floor_le z.2, Int.lt_floor_add_one z.2]
  have hwK : (w.1, w.2 + ((-n : ℤ) : ℝ)) ∈ Icc (0 : ℝ) T ×ˢ Icc (-1 : ℝ) 2 := by
    have h1 := (abs_lt.mp (hx.trans_le (min_le_right _ _)))
    refine ⟨hw, ?_, ?_⟩ <;> push_cast <;>
      linarith [Int.floor_le z.2, Int.lt_floor_add_one z.2]
  have hd : dist (z.1, z.2 + ((-n : ℤ) : ℝ)) (w.1, w.2 + ((-n : ℤ) : ℝ)) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt (ht.trans_le (min_le_left _ _)) ?_
    have : z.2 + ((-n : ℤ) : ℝ) - (w.2 + ((-n : ℤ) : ℝ)) = z.2 - w.2 := by ring
    rw [this]; exact hx.trans_le (min_le_left _ _)
  have := hδU _ hzK _ hwK hd
  rw [Real.dist_eq, hz', hw'] at this
  exact this

theorem doubled_shift {u v : ℝ × ℝ → ℝ} (hup : ∀ t x, u (t, x + 1) = u (t, x))
    (hvp : ∀ t x, v (t, x + 1) = v (t, x)) (ε η T : ℝ) (z w : ℝ × ℝ) (n : ℤ) :
    doubled u v ε η T (z.1, z.2 + n) (w.1, w.2 + n) = doubled u v ε η T z w := by
  simp only [doubled, shift_int hup, shift_int hvp]
  ring_nf

theorem doubled_level {T ε η c₀ Mu Mv : ℝ} {u v : ℝ × ℝ → ℝ}
    (hMu : ∀ z : ℝ × ℝ, z.1 ∈ Icc 0 T → |u z| ≤ Mu)
    (hMv : ∀ z : ℝ × ℝ, z.1 ∈ Icc 0 T → |v z| ≤ Mv)
    (hε : 0 < ε) (hη : 0 < η) (hc₀ : 0 < c₀) {z w : ℝ × ℝ}
    (hz : z.1 ∈ Ico 0 T) (hw : w.1 ∈ Ico 0 T) (hc : c₀ ≤ doubled u v ε η T z w) :
    z.1 ≤ T - η / (2 * (Mu + Mv) + 1) ∧ w.1 ≤ T - η / (2 * (Mu + Mv) + 1) ∧
      |z.2 - w.2| ≤ 4 * (Mu + Mv) * ε + 1 ∧
      ((z.2 - w.2) ^ 2 + (z.1 - w.1) ^ 2) / (2 * ε) ≤ Mu + Mv := by
  have hzT : 0 < T - z.1 := by linarith [hz.2]
  have hwT : 0 < T - w.1 := by linarith [hw.2]
  have hu' := abs_le.mp (hMu z (Ico_subset_Icc_self hz))
  have hv' := abs_le.mp (hMv w (Ico_subset_Icc_self hw))
  have hM0 : 0 ≤ Mu + Mv := by linarith
  have hp1 : 0 < η / (T - z.1) := by positivity
  have hp2 : 0 < η / (T - w.1) := by positivity
  have hq : 0 ≤ ((z.2 - w.2) ^ 2 + (z.1 - w.1) ^ 2) / (2 * ε) := by positivity
  simp only [doubled] at hc
  have hsum : ((z.2 - w.2) ^ 2 + (z.1 - w.1) ^ 2) / (2 * ε) + η / (T - z.1) +
      η / (T - w.1) ≤ Mu + Mv := by linarith
  have hρ : ∀ a : ℝ, 0 < a → η / a ≤ Mu + Mv → η / (2 * (Mu + Mv) + 1) ≤ a := by
    intro a ha h
    rw [div_le_iff₀ ha] at h
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨?_, ?_, ?_, by linarith⟩
  · have := hρ _ hzT (by linarith); linarith
  · have := hρ _ hwT (by linarith); linarith
  · have hsq : (z.2 - w.2) ^ 2 ≤ 2 * ε * (Mu + Mv) := by
      have h1 : ((z.2 - w.2) ^ 2 + (z.1 - w.1) ^ 2) / (2 * ε) ≤ Mu + Mv := by linarith
      rw [div_le_iff₀ (by positivity)] at h1
      nlinarith [sq_nonneg (z.1 - w.1)]
    rcases le_or_gt |z.2 - w.2| 1 with h | h
    · have : 0 ≤ 4 * (Mu + Mv) * ε := by positivity
      linarith
    · have : |z.2 - w.2| ≤ |z.2 - w.2| ^ 2 := by nlinarith
      rw [sq_abs] at this
      nlinarith

-- The compact window of the maximization.
def window (T ρ r : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (Icc 0 (T - ρ) ×ˢ Icc 0 1) ×ˢ (Icc 0 (T - ρ) ×ˢ Icc (-r) (1 + r))

theorem continuousOn_doubled {T ρ r ε η : ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T ×ˢ univ)) (hv : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hρ : 0 < ρ) :
    ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => doubled u v ε η T p.1 p.2) (window T ρ r) := by
  have hmapsu : MapsTo (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1) (window T ρ r) (Icc 0 T ×ˢ univ) :=
    fun p hp => ⟨⟨hp.1.1.1, hp.1.1.2.trans (by linarith)⟩, mem_univ _⟩
  have hmapsv : MapsTo (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2) (window T ρ r) (Icc 0 T ×ˢ univ) :=
    fun p hp => ⟨⟨hp.2.1.1, hp.2.1.2.trans (by linarith)⟩, mem_univ _⟩
  have h1 : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => u p.1) (window T ρ r) :=
    hu.comp continuousOn_fst hmapsu
  have h2 : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => v p.2) (window T ρ r) :=
    hv.comp continuousOn_snd hmapsv
  have h3 : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((p.1.2 - p.2.2) ^ 2 + (p.1.1 - p.2.1) ^ 2) / (2 * ε)) (window T ρ r) := by
    apply Continuous.continuousOn; fun_prop
  have h4 : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => η / (T - p.1.1)) (window T ρ r) := by
    refine continuousOn_const.div (Continuous.continuousOn (by fun_prop)) ?_
    intro p hp; have := hp.1.1.2; linarith
  have h5 : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => η / (T - p.2.1)) (window T ρ r) := by
    refine continuousOn_const.div (Continuous.continuousOn (by fun_prop)) ?_
    intro p hp; have := hp.2.1.2; linarith
  exact (((h1.sub h2).sub h3).sub h4).sub h5

theorem floor_shift (x : ℝ) : 0 ≤ x + ((-⌊x⌋ : ℤ) : ℝ) ∧ x + ((-⌊x⌋ : ℤ) : ℝ) < 1 := by
  push_cast
  exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩

-- **A global maximizer of a periodic doubled functional.**
theorem exists_global_max {T ρ r c₀ : ℝ} (Φ : ℝ × ℝ → ℝ × ℝ → ℝ) (hr : 0 ≤ r)
    (hcont : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Φ p.1 p.2) (window T ρ r))
    (hper : ∀ z w : ℝ × ℝ, ∀ n : ℤ, Φ (z.1, z.2 + n) (w.1, w.2 + n) = Φ z w)
    (hlevel : ∀ z w : ℝ × ℝ, z.1 ∈ Ico 0 T → w.1 ∈ Ico 0 T → c₀ ≤ Φ z w →
      z.1 ≤ T - ρ ∧ w.1 ≤ T - ρ ∧ |z.2 - w.2| ≤ r)
    (hρT : ∀ t, t ≤ T - ρ → t < T)
    {z₀ : ℝ × ℝ} (hz₀ : z₀.1 ∈ Ico 0 T) (hΦ0 : Φ z₀ z₀ = c₀) :
    ∃ zh wh : ℝ × ℝ, zh.1 ∈ Ico 0 T ∧ wh.1 ∈ Ico 0 T ∧ c₀ ≤ Φ zh wh ∧
      ∀ z w : ℝ × ℝ, z.1 ∈ Ico 0 T → w.1 ∈ Ico 0 T → Φ z w ≤ Φ zh wh := by
  have hScpt : IsCompact (window T ρ r) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  set z₁ : ℝ × ℝ := (z₀.1, z₀.2 + ((-⌊z₀.2⌋ : ℤ) : ℝ)) with hz₁
  have hΦz₁ : Φ z₁ z₁ = c₀ := by rw [hz₁, hper z₀ z₀, hΦ0]
  have hb := floor_shift z₀.2
  have hz₁S : (z₁, z₁) ∈ window T ρ r := by
    have hl := hlevel z₁ z₁ hz₀ hz₀ hΦz₁.ge
    exact ⟨⟨⟨hz₀.1, hl.1⟩, hb.1, hb.2.le⟩, ⟨hz₀.1, hl.1⟩, by linarith [hb.1], by linarith [hb.2]⟩
  obtain ⟨p, hpS, hpmax⟩ := hScpt.exists_isMaxOn ⟨_, hz₁S⟩ hcont
  have hge : c₀ ≤ Φ p.1 p.2 := hΦz₁ ▸ hpmax hz₁S
  refine ⟨p.1, p.2, ⟨hpS.1.1.1, hρT _ hpS.1.1.2⟩, ⟨hpS.2.1.1, hρT _ hpS.2.1.2⟩, hge, ?_⟩
  intro z w hz hw
  rw [← hper z w (-⌊z.2⌋)]
  by_cases hc : c₀ ≤ Φ (z.1, z.2 + ((-⌊z.2⌋ : ℤ) : ℝ)) (w.1, w.2 + ((-⌊z.2⌋ : ℤ) : ℝ))
  · have hl := hlevel (z.1, z.2 + ((-⌊z.2⌋ : ℤ) : ℝ)) (w.1, w.2 + ((-⌊z.2⌋ : ℤ) : ℝ)) hz hw hc
    have hbz := floor_shift z.2
    have habs := abs_le.mp hl.2.2
    have hmem : ((z.1, z.2 + ((-⌊z.2⌋ : ℤ) : ℝ)), (w.1, w.2 + ((-⌊z.2⌋ : ℤ) : ℝ))) ∈
        window T ρ r := by
      refine ⟨⟨⟨hz.1, hl.1⟩, hbz.1, hbz.2.le⟩, ⟨hw.1, hl.2.1⟩, ?_, ?_⟩
      · linarith [habs.1, habs.2, hbz.1, hbz.2]
      · linarith [habs.1, habs.2, hbz.1, hbz.2]
    exact hpmax hmem
  · exact (lt_of_not_ge hc).le.trans hge

-- **The spatial gap at a maximizer is of order `ε`.**
theorem gap_le {T ε η L : ℝ} {u v : ℝ × ℝ → ℝ} (hε : 0 < ε)
    (hL : ∀ t ∈ Icc 0 T, ∀ x y : ℝ, u (t, x) - u (t, y) ≤ L * |x - y|) (hL0 : 0 ≤ L)
    {th xh sh yh : ℝ} (hth : th ∈ Ico 0 T)
    (hmax : doubled u v ε η T (th, yh) (sh, yh) ≤ doubled u v ε η T (th, xh) (sh, yh)) :
    |xh - yh| ≤ 2 * L * ε := by
  simp only [doubled, sub_self] at hmax
  have hLx := hL th (Ico_subset_Icc_self hth) xh yh
  have hq : (xh - yh) ^ 2 / (2 * ε) ≤ L * |xh - yh| := by
    have e1 : ((0 : ℝ) ^ 2 + (th - sh) ^ 2) / (2 * ε) =
        ((xh - yh) ^ 2 + (th - sh) ^ 2) / (2 * ε) - (xh - yh) ^ 2 / (2 * ε) := by ring
    linarith
  rw [div_le_iff₀ (by positivity), ← sq_abs] at hq
  rcases eq_or_lt_of_le (abs_nonneg (xh - yh)) with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

end PeriodicTimeComparison

set_option maxHeartbeats 1600000 in
-- The single contradiction argument elaborates many real-arithmetic side goals.
open PeriodicTimeComparison in
-- The half-open strip `[0, T)` of the comparison.
theorem le_of_periodic_timeOp_Ico {T : ℝ} (H : ℝ → ℝ → ℝ)
    (hH : ∀ R : ℝ, ∃ C : ℝ, ∀ x y q : ℝ, |q| ≤ R → H x q - H y q ≤ C * |x - y|)
    {u v : ℝ × ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hup : ∀ t x, u (t, x + 1) = u (t, x)) (hvp : ∀ t x, v (t, x + 1) = v (t, x))
    (hL : ∃ L : ℝ, ∀ t ∈ Icc 0 T, ∀ x y : ℝ, u (t, x) - u (t, y) ≤ L * |x - y|)
    (hsub : IsViscositySubsolution (timeOp H) {z | z.1 ∈ Ioo 0 T} u)
    (hsup : IsViscositySupersolution (timeOp H) {z | z.1 ∈ Ioo 0 T} v)
    (h0 : ∀ x, u (0, x) ≤ v (0, x)) :
    ∀ z₀ : ℝ × ℝ, z₀.1 ∈ Ico 0 T → u z₀ ≤ v z₀ := by
  intro z₀ hz₀
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hδ : 0 < u z₀ - v z₀ := by linarith
  have hT : 0 < T := hz₀.1.trans_lt hz₀.2
  obtain ⟨Mu, hMu0, hMu⟩ := exists_bound hu hup
  obtain ⟨Mv, hMv0, hMv⟩ := exists_bound hv hvp
  obtain ⟨L, hL⟩ := hL
  obtain ⟨C, hC⟩ := hH (2 * max L 1)
  have hL1 : 0 < max L 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC1 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hTz : 0 < T - z₀.1 := by linarith [hz₀.2]
  obtain ⟨η, hη, hηdef⟩ : ∃ η : ℝ, 0 < η ∧ η = (u z₀ - v z₀) * (T - z₀.1) / 4 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨θu, hθu, hUu⟩ := uniform hu hup (half_pos hδ)
  obtain ⟨θv, hθv, hUv⟩ := uniform hv hvp (half_pos hδ)
  obtain ⟨θ, hθ, hθu', hθv'⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ θu ∧ θ ≤ θv :=
    ⟨min θu θv, lt_min hθu hθv, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ θ / (4 * max L 1) ∧
      ε ≤ θ ^ 2 / (8 * (Mu + Mv + 1)) ∧ ε ≤ η / (2 * max C 1 * max L 1 * T ^ 2) :=
    ⟨min (min (θ / (4 * max L 1)) (θ ^ 2 / (8 * (Mu + Mv + 1))))
        (η / (2 * max C 1 * max L 1 * T ^ 2)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hc₀ : 0 < (u z₀ - v z₀) / 2 := by positivity
  have hΦ0 : doubled u v ε η T z₀ z₀ = (u z₀ - v z₀) / 2 := by
    simp only [doubled, hηdef]
    field_simp
    ring
  have hρ : 0 < η / (2 * (Mu + Mv) + 1) := by positivity
  obtain ⟨⟨th, xh⟩, ⟨sh, yh⟩, hth, hsh, hge, hglob⟩ :=
    exists_global_max (T := T) (ρ := η / (2 * (Mu + Mv) + 1)) (r := 4 * (Mu + Mv) * ε + 1)
      (doubled u v ε η T) (by positivity) (continuousOn_doubled hu hv hρ)
      (doubled_shift hup hvp ε η T)
      (fun z w hz hw hc => by
        have := doubled_level hMu hMv hε hη hc₀ hz hw hc
        exact ⟨this.1, this.2.1, this.2.2.1⟩)
      (fun t ht => by linarith) hz₀ hΦ0
  simp only at hth hsh
  have hgap := gap_le hε (fun t ht x y => (hL t ht x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) hL1.le hth
    (hglob (th, yh) (sh, yh) hth hsh)
  have hlev := doubled_level hMu hMv hε hη hc₀ hth hsh hge
  simp only at hlev
  have htime : |th - sh| < θ := by
    have h1 := hlev.2.2.2
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : (th - sh) ^ 2 ≤ (Mu + Mv) * (2 * ε) := by nlinarith [sq_nonneg (xh - yh)]
    have h3 : (Mu + Mv) * (2 * ε) < θ ^ 2 := by
      have h4 : (Mu + Mv) * (2 * ε) ≤ (Mu + Mv) * (2 * (θ ^ 2 / (8 * (Mu + Mv + 1)))) := by
        gcongr
      have h5 : (Mu + Mv) * (2 * (θ ^ 2 / (8 * (Mu + Mv + 1)))) < θ ^ 2 := by
        rw [show (Mu + Mv) * (2 * (θ ^ 2 / (8 * (Mu + Mv + 1)))) =
            θ ^ 2 * ((Mu + Mv) / (4 * (Mu + Mv + 1))) by field_simp; ring]
        have : (Mu + Mv) / (4 * (Mu + Mv + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        have hθ2 : 0 < θ ^ 2 := by positivity
        nlinarith
      linarith
    exact abs_lt_of_sq_lt_sq (h2.trans_lt h3) hθ.le
  have hspace : |xh - yh| < θ := by
    have h1 := mul_le_mul_of_nonneg_left hε1 (by positivity : (0 : ℝ) ≤ 2 * max L 1)
    rw [show 2 * max L 1 * (θ / (4 * max L 1)) = θ / 2 by field_simp; ring] at h1
    linarith
  have hTt : 0 < T - th := by linarith [hth.2]
  have hTs : 0 < T - sh := by linarith [hsh.2]
  have hval : (u z₀ - v z₀) / 2 ≤ u (th, xh) - v (sh, yh) := by
    have hp1 : 0 < η / (T - th) := by positivity
    have hp2 : 0 < η / (T - sh) := by positivity
    have hq : 0 ≤ ((xh - yh) ^ 2 + (th - sh) ^ 2) / (2 * ε) := by positivity
    simp only [doubled] at hge
    linarith
  have hth0 : 0 < th := by
    rcases eq_or_lt_of_le hth.1 with h | h
    · exfalso
      have hd := hUv (th, xh) (sh, yh) (Ico_subset_Icc_self hth) (Ico_subset_Icc_self hsh)
        (htime.trans_le hθv') (hspace.trans_le hθv')
      have h1 := (abs_lt.mp hd).2
      have h0' := h0 xh
      rw [h] at h0'
      linarith
    · exact h
  have hsh0 : 0 < sh := by
    rcases eq_or_lt_of_le hsh.1 with h | h
    · exfalso
      have hd := hUu (th, xh) (sh, yh) (Ico_subset_Icc_self hth) (Ico_subset_Icc_self hsh)
        (htime.trans_le hθu') (hspace.trans_le hθu')
      have h1 := (abs_lt.mp hd).2
      have h0' := h0 yh
      rw [h] at h0'
      linarith
    · exact h
  have hcore := core H le_rfl hε hη.le hsub hsup (zh := (th, xh)) (wh := (sh, yh))
    ⟨hth0, hth.2⟩ ⟨hsh0, hsh.2⟩ (fun z w hz hw => hglob z w hz hw)
  simp only at hcore
  have hqR : |(xh - yh) / ε| ≤ 2 * max L 1 := by
    rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]; linarith
  have hHle := hC xh yh _ hqR
  have hCle : C * |xh - yh| ≤ max C 1 * |xh - yh| :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have hpen1 : η / T ^ 2 ≤ η / (T - th) ^ 2 := by
    apply div_le_div_of_nonneg_left hη.le (by positivity)
    nlinarith
  have hpen2 : η / T ^ 2 ≤ η / (T - sh) ^ 2 := by
    apply div_le_div_of_nonneg_left hη.le (by positivity)
    nlinarith
  have hsmall : max C 1 * (2 * max L 1 * ε) ≤ η / T ^ 2 := by
    have := mul_le_mul_of_nonneg_left hε3 (by positivity : (0 : ℝ) ≤ 2 * max C 1 * max L 1)
    rw [show 2 * max C 1 * max L 1 * (η / (2 * max C 1 * max L 1 * T ^ 2)) = η / T ^ 2 by
      field_simp] at this
    linarith
  have hgapC : max C 1 * |xh - yh| ≤ max C 1 * (2 * max L 1 * ε) :=
    mul_le_mul_of_nonneg_left hgap hC1.le
  have hpos : 0 < η / T ^ 2 := by positivity
  linarith

open PeriodicTimeComparison in
/-- **Comparison for `∂ₜu = H(x, ∂ₓu)` with periodic space variable.** Let `H : ℝ → ℝ → ℝ`
satisfy, for every `R`, a bound `H x q - H y q ≤ C * |x - y|` for all `x, y` and `|q| ≤ R`. Let
`u` be a viscosity subsolution and `v` a viscosity supersolution of `∂ₜw - H(x, ∂ₓw) = 0`
(the operator `timeOp H`) on the strip `{z | z.1 ∈ (0, T)}` of `ℝ × ℝ` (time, space), both
continuous on `[0, T] × ℝ` and `1`-periodic in space, with `u` Lipschitz in space uniformly for
`t ∈ [0, T]`. If `u (0, x) ≤ v (0, x)` for all `x`, then `u ≤ v` on `[0, T] × ℝ`.

Source: derived here, by the doubling-of-variables argument for viscosity solutions. -/
theorem le_of_periodic_timeOp {T : ℝ} (H : ℝ → ℝ → ℝ)
    (hH : ∀ R : ℝ, ∃ C : ℝ, ∀ x y q : ℝ, |q| ≤ R → H x q - H y q ≤ C * |x - y|)
    {u v : ℝ × ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hup : ∀ t x, u (t, x + 1) = u (t, x)) (hvp : ∀ t x, v (t, x + 1) = v (t, x))
    (hL : ∃ L : ℝ, ∀ t ∈ Icc 0 T, ∀ x y : ℝ, u (t, x) - u (t, y) ≤ L * |x - y|)
    (hsub : IsViscositySubsolution (timeOp H) {z | z.1 ∈ Ioo 0 T} u)
    (hsup : IsViscositySupersolution (timeOp H) {z | z.1 ∈ Ioo 0 T} v)
    (h0 : ∀ x, u (0, x) ≤ v (0, x)) :
    ∀ z : ℝ × ℝ, z.1 ∈ Icc 0 T → u z ≤ v z := by
  have hmain := le_of_periodic_timeOp_Ico H hH hu hv hup hvp hL hsub hsup h0
  rintro ⟨t, x⟩ hz
  simp only at hz
  rcases eq_or_lt_of_le hz.2 with hzT | hzT
  · rcases eq_or_lt_of_le hz.1 with h0z | h0z
    · subst h0z; exact h0 x
    · have hcz : ContinuousWithinAt (fun s => u (s, x) - v (s, x)) (Icc 0 T) t := by
        have hmaps : MapsTo (fun s : ℝ => (s, x)) (Icc 0 T) (Icc 0 T ×ˢ univ) :=
          fun s hs => ⟨hs, mem_univ _⟩
        exact ((hu.comp (Continuous.continuousOn (by fun_prop)) hmaps).sub
          (hv.comp (Continuous.continuousOn (by fun_prop)) hmaps)) t hz
      have hsub' : 𝓝[<] t ≤ 𝓝[Icc 0 T] t :=
        nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT h0z)
          (fun s hs => ⟨hs.1.le, hzT ▸ hs.2.le⟩))
      have hlim := hcz.tendsto.mono_left hsub'
      have hev : ∀ᶠ s in 𝓝[<] t, u (s, x) - v (s, x) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT h0z] with s hs
        have := hmain (s, x) ⟨hs.1.le, hzT ▸ hs.2⟩
        linarith
      have := le_of_tendsto hlim hev
      linarith
  · exact hmain (t, x) ⟨hz.1, hzT⟩

end MathlibExt.Analysis.ViscositySolution
