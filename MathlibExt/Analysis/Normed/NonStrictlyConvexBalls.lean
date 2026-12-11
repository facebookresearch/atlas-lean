/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Unit balls that are not strictly convex

The unit ball of a normed space is strictly convex when $\|\lambda x+(1-\lambda)y\|<1$ for all
distinct unit vectors $x,y$ and $0<\lambda<1$. This fails for $L^1([0,1])$, $L^\infty([0,1])$ and
$C([0,1])$: in each space two distinct unit vectors have a midpoint of norm one.

* In $L^1$: twice the indicators of $[0,1/2]$ and of $(1/2,1]$.
* In $L^\infty$: the constant $1$ and the indicator of $[0,1/2]$.
* In $C([0,1])$: the constant $1$ and the identity.
-/

public section

open MeasureTheory Set

namespace NonStrictlyConvexBalls

/-- Lebesgue measure on `[0, 1]`, as a measure on the real line. -/
local notation "μ" => (volume.restrict (Icc (0 : ℝ) 1))

private theorem mu_Icc_half : μ (Icc 0 (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  rw [Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc le_rfl (by norm_num)), Real.volume_Icc]
  norm_num

private theorem mu_Ioc_half : μ (Ioc (1 / 2) 1) = ENNReal.ofReal (1 / 2) := by
  rw [Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)),
    Real.volume_Ioc]
  norm_num

private theorem mu_Icc : μ (Icc 0 1) = 1 := by
  rw [Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc]
  norm_num

private instance : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

private theorem mu_ne_top (s : Set ℝ) : μ s ≠ ⊤ := measure_ne_top _ _

/-- An `Lp` function equal to `c` almost everywhere on `S` dominates the indicator of `S`. -/
private theorem norm_indicator_le {p : ENNReal} {S : Set ℝ} (hS : MeasurableSet S)
    (hμS : μ S ≠ ⊤) (c : ℝ) (f : Lp ℝ p μ) (hf : ∀ᵐ x ∂μ, x ∈ S → f x = c) :
    ‖indicatorConstLp p hS hμS c‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [indicatorConstLp_coeFn_mem (p := p) (hs := hS) (hμs := hμS) (c := c),
    indicatorConstLp_coeFn_notMem (p := p) (hs := hS) (hμs := hμS) (c := c), hf]
    with x h1 h2 h3
  by_cases hx : x ∈ S
  · rw [h1 hx, h3 hx]
  · rw [h2 hx, norm_zero]; exact norm_nonneg _

private theorem mem_A_not_B {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 2)) : z ∉ Ioc (1 / 2 : ℝ) 1 :=
  fun h ↦ absurd hz.2 (not_le.mpr h.1)

private theorem mem_A_or_B {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    z ∈ Icc (0 : ℝ) (1 / 2) ∨ z ∈ Ioc (1 / 2 : ℝ) 1 := by
  rcases le_or_gt z (1 / 2) with h | h
  · exact Or.inl ⟨hz.1, h⟩
  · exact Or.inr ⟨h, hz.2⟩

/-- **The unit ball of $L^1([0,1])$ is not strictly convex.** For Lebesgue measure on $[0,1]$
there are $x\ne y$ in $L^1$ with $\|x\|=\|y\|=1$ and some $0<\lambda<1$ such that
$\|\lambda x+(1-\lambda)y\|$ is not less than one.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 18.9(2), p. 194, https://bass.math.uconn.edu/. The example is derived here. -/
theorem not_strictlyConvex_unitBall_L1 :
    ¬ ∀ x y : Lp ℝ 1 μ, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y →
      ∀ t ∈ Ioo (0 : ℝ) 1, ‖t • x + (1 - t) • y‖ < 1 := by
  intro h
  set x := indicatorConstLp 1 measurableSet_Icc (mu_ne_top (Icc 0 (1 / 2))) (2 : ℝ) with hxdef
  set y := indicatorConstLp 1 measurableSet_Ioc (mu_ne_top (Ioc (1 / 2) 1)) (2 : ℝ) with hydef
  have hx : ‖x‖ = 1 := by
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, measureReal_def, mu_Icc_half]
    norm_num
  have hy : ‖y‖ = 1 := by
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, measureReal_def, mu_Ioc_half]
    norm_num
  have hxy : x ≠ y := by
    intro hxy
    have hle := norm_indicator_le measurableSet_Icc (mu_ne_top (Icc (0 : ℝ) (1 / 2))) 2 (x - y)
      (by
        filter_upwards [Lp.coeFn_sub x y, indicatorConstLp_coeFn_mem (p := 1)
          (hs := measurableSet_Icc) (hμs := mu_ne_top (Icc (0 : ℝ) (1 / 2))) (c := (2 : ℝ)),
          indicatorConstLp_coeFn_notMem (p := 1) (hs := measurableSet_Ioc)
          (hμs := mu_ne_top (Ioc (1 / 2 : ℝ) 1)) (c := (2 : ℝ))] with z h1 h2 h3 hz
        rw [h1, Pi.sub_apply, h2 hz, h3 (mem_A_not_B hz), sub_zero])
    rw [hxy, sub_self, norm_zero, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top,
      measureReal_def, mu_Icc_half] at hle
    norm_num at hle
  have hm := h x y hx hy hxy (1 / 2) ⟨by norm_num, by norm_num⟩
  have hle := norm_indicator_le measurableSet_Icc (mu_ne_top (Icc (0 : ℝ) 1)) 1
    ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y)
    (by
      filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • x) ((1 - 1 / 2 : ℝ) • y),
        Lp.coeFn_smul (1 / 2 : ℝ) x, Lp.coeFn_smul (1 - 1 / 2 : ℝ) y,
        indicatorConstLp_coeFn_mem (p := 1) (hs := measurableSet_Icc)
          (hμs := mu_ne_top (Icc (0 : ℝ) (1 / 2))) (c := (2 : ℝ)),
        indicatorConstLp_coeFn_notMem (p := 1) (hs := measurableSet_Icc)
          (hμs := mu_ne_top (Icc (0 : ℝ) (1 / 2))) (c := (2 : ℝ)),
        indicatorConstLp_coeFn_mem (p := 1) (hs := measurableSet_Ioc)
          (hμs := mu_ne_top (Ioc (1 / 2 : ℝ) 1)) (c := (2 : ℝ)),
        indicatorConstLp_coeFn_notMem (p := 1) (hs := measurableSet_Ioc)
          (hμs := mu_ne_top (Ioc (1 / 2 : ℝ) 1)) (c := (2 : ℝ))]
        with z h1 h2 h3 hxA hxA' hyB hyB' hz
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      rcases mem_A_or_B hz with hA | hB
      · rw [hxA hA, hyB' (mem_A_not_B hA)]; norm_num
      · rw [hxA' (fun hA ↦ mem_A_not_B hA hB), hyB hB]; norm_num)
  rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, measureReal_def, mu_Icc] at hle
  norm_num at hle
  linarith

/-- **The unit ball of $L^\infty([0,1])$ is not strictly convex.** For Lebesgue measure on
$[0,1]$ there are $x\ne y$ in $L^\infty$ with $\|x\|=\|y\|=1$ and some $0<\lambda<1$ such that
$\|\lambda x+(1-\lambda)y\|$ is not less than one.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 18.9(2), p. 194, https://bass.math.uconn.edu/. The example is derived here. -/
theorem not_strictlyConvex_unitBall_Linfty :
    ¬ ∀ x y : Lp ℝ ⊤ μ, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y →
      ∀ t ∈ Ioo (0 : ℝ) 1, ‖t • x + (1 - t) • y‖ < 1 := by
  intro h
  have hI : μ (Icc 0 1) ≠ 0 := by rw [mu_Icc]; exact one_ne_zero
  have hA : μ (Icc 0 (1 / 2)) ≠ 0 := by rw [mu_Icc_half]; norm_num
  have hB : μ (Ioc (1 / 2) 1) ≠ 0 := by rw [mu_Ioc_half]; norm_num
  set x := indicatorConstLp ⊤ measurableSet_Icc (mu_ne_top (Icc 0 1)) (1 : ℝ) with hxdef
  set y := indicatorConstLp ⊤ measurableSet_Icc (mu_ne_top (Icc 0 (1 / 2))) (1 : ℝ) with hydef
  have hx : ‖x‖ = 1 := by rw [norm_indicatorConstLp_top hI, norm_one]
  have hy : ‖y‖ = 1 := by rw [norm_indicatorConstLp_top hA, norm_one]
  have hxy : x ≠ y := by
    intro hxy
    have hle := norm_indicator_le measurableSet_Ioc (mu_ne_top (Ioc (1 / 2 : ℝ) 1)) 1 (x - y)
      (by
        filter_upwards [Lp.coeFn_sub x y, indicatorConstLp_coeFn_mem (p := ⊤)
          (hs := measurableSet_Icc) (hμs := mu_ne_top (Icc (0 : ℝ) 1)) (c := (1 : ℝ)),
          indicatorConstLp_coeFn_notMem (p := ⊤) (hs := measurableSet_Icc)
          (hμs := mu_ne_top (Icc (0 : ℝ) (1 / 2))) (c := (1 : ℝ))] with z h1 h2 h3 hz
        rw [h1, Pi.sub_apply, h2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)
          hz), h3 (fun hA ↦ mem_A_not_B hA hz), sub_zero])
    rw [hxy, sub_self, norm_zero, norm_indicatorConstLp_top hB, norm_one] at hle
    norm_num at hle
  have hm := h x y hx hy hxy (1 / 2) ⟨by norm_num, by norm_num⟩
  have hle := norm_indicator_le measurableSet_Icc (mu_ne_top (Icc (0 : ℝ) (1 / 2))) 1
    ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y)
    (by
      filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • x) ((1 - 1 / 2 : ℝ) • y),
        Lp.coeFn_smul (1 / 2 : ℝ) x, Lp.coeFn_smul (1 - 1 / 2 : ℝ) y,
        indicatorConstLp_coeFn_mem (p := ⊤) (hs := measurableSet_Icc)
          (hμs := mu_ne_top (Icc (0 : ℝ) 1)) (c := (1 : ℝ)),
        indicatorConstLp_coeFn_mem (p := ⊤) (hs := measurableSet_Icc)
          (hμs := mu_ne_top (Icc (0 : ℝ) (1 / 2))) (c := (1 : ℝ))]
        with z h1 h2 h3 hxI hyA hz
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hxI (Icc_subset_Icc le_rfl (by norm_num) hz), hyA hz]
      norm_num)
  rw [norm_indicatorConstLp_top hA, norm_one] at hle
  linarith

/-- **The unit ball of $C([0,1])$ is not strictly convex.** In $C([0,1])$, normed by the
maximum of $|f|$, there are $x\ne y$ with $\|x\|=\|y\|=1$ and some
$0<\lambda<1$ such that $\|\lambda x+(1-\lambda)y\|$ is not less than one.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 18.9(2), p. 194, https://bass.math.uconn.edu/. The example is derived here. -/
theorem not_strictlyConvex_unitBall_continuousMap :
    ¬ ∀ x y : C(Icc (0 : ℝ) 1, ℝ), ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y →
      ∀ t ∈ Ioo (0 : ℝ) 1, ‖t • x + (1 - t) • y‖ < 1 := by
  intro h
  set x : C(Icc (0 : ℝ) 1, ℝ) := 1
  set y : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ t.1, continuous_subtype_val⟩
  have one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hle1 : ∀ f : C(Icc (0 : ℝ) 1, ℝ), f ⟨1, one_mem⟩ = 1 → 1 ≤ ‖f‖ := fun f hf ↦ by
    have := f.norm_coe_le_norm ⟨1, one_mem⟩
    rwa [hf, norm_one] at this
  have hx : ‖x‖ = 1 := le_antisymm
    ((ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ by simp [x]) (hle1 x (by simp [x]))
  have hy : ‖y‖ = 1 := le_antisymm
    ((ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ by
      simp only [y, ContinuousMap.coe_mk, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [t.2.1], t.2.2⟩)
    (hle1 y rfl)
  have hxy : x ≠ y := fun hxy ↦ by
    have := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨0, le_rfl, zero_le_one⟩) hxy
    simp [x, y] at this
  have hm := h x y hx hy hxy (1 / 2) ⟨by norm_num, by norm_num⟩
  have := hle1 ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y) (by simp [x, y])
  linarith

end NonStrictlyConvexBalls
