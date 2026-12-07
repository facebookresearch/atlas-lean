/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.ThreeRegimeDosing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-regime dosing with Michaelis–Menten pharmacodynamics

For positive exposure weights and nonnegative dose bounds, this module proves the
three-regime channel specifications and pointwise Hamiltonian minimization. The proof
uses channel objective inequalities and strict convexity for interior uniqueness.

Sources: Bereket Sitotaw Kidane, Md Samiul Haque Motayed, and Shuo Wang,
"Optimal chemo–immunotherapy scheduling: A hybrid QPSO–SQP approach with
Michaelis–Menten pharmacodynamics", Discrete and Continuous Dynamical Systems - B
38 (2026), 280–302, https://doi.org/10.3934/dcdsb.2026072;
arXiv:2609.11213, https://doi.org/10.48550/arXiv.2609.11213,
Section 2 (model), Section 3, Proposition 1, Appendix A (adjoints), and
Appendix B (interior arcs). Locators refer to the arXiv version.
-/

@[expose] public section

namespace Domains.Biology.ThreeRegimeDosing

open Domains.Biology.CancerGenomics.ThreeRegimeDosing
open Set Filter
open scoped Topology

private lemma channel_hasDerivAt (a φ q : ℝ) (hq : -1 < q) :
    HasDerivAt (channelObjective a φ) (a + φ / (1 + q) ^ 2) q := by
  have hn : 1 + q ≠ 0 := by linarith
  unfold channelObjective
  convert ((hasDerivAt_id q).const_mul a).add
    (((hasDerivAt_id q).const_mul φ).div ((hasDerivAt_id q).const_add 1) hn) using 1
  · rfl
  · dsimp
    field_simp
    ring

private lemma channel_hasDerivAt_deriv (a φ q : ℝ) (hq : -1 < q) :
    HasDerivAt (deriv (channelObjective a φ)) (-2 * φ / (1 + q) ^ 3) q := by
  have hn : 1 + q ≠ 0 := by linarith
  have he : deriv (channelObjective a φ) =ᶠ[𝓝 q]
      (fun r => a + φ / (1 + r) ^ 2) := by
    filter_upwards [Ioi_mem_nhds hq] with r hr
    exact (channel_hasDerivAt a φ r hr).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert (hasDerivAt_const q a).add
    ((hasDerivAt_const q φ).div (((hasDerivAt_id q).const_add 1).pow 2)
      (pow_ne_zero 2 hn)) using 1
  · rfl
  · dsimp
    field_simp
    ring


private lemma channel_minOn (a φ m w : ℝ) (hw : w ∈ Icc 0 m)
    (h : ∀ q ∈ Icc 0 m, 0 ≤ (q - w) * (a * (1 + q) * (1 + w) + φ)) :
    IsMinOn (channelObjective a φ) (Icc 0 m) w := by
  intro q hq
  have hq' : 0 < 1 + q := by linarith [hq.1]
  have hw' : 0 < 1 + w := by linarith [hw.1]
  have he : channelObjective a φ q - channelObjective a φ w =
      (q - w) * (a * (1 + q) * (1 + w) + φ) / ((1 + q) * (1 + w)) := by
    unfold channelObjective
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ div_nonneg (h q hq) (mul_pos hq' hw').le)

private lemma channel_interior (a φ m : ℝ) (ha : 0 < a) (hm : 0 ≤ m)
    (hφ : -a * (1 + m) ^ 2 < φ ∧ φ < -a) :
    let w := -1 + Real.sqrt (-φ / a)
    w ∈ Ioo 0 m ∧ φ = -a * (1 + w) ^ 2 := by
  have hr : 0 ≤ -φ / a := div_nonneg (by linarith [hφ.2]) ha.le
  have hs := Real.sq_sqrt hr
  have hs' : 0 ≤ Real.sqrt (-φ / a) := Real.sqrt_nonneg _
  have he : a * Real.sqrt (-φ / a) ^ 2 = -φ := by
    rw [hs, mul_div_cancel₀ _ ha.ne']
  have hlow : 1 < Real.sqrt (-φ / a) := by
    nlinarith [mul_pos ha (by linarith : 0 < 1 + Real.sqrt (-φ / a))]
  have hhigh : Real.sqrt (-φ / a) < 1 + m := by
    nlinarith [mul_pos ha (by linarith : 0 < Real.sqrt (-φ / a) + (1 + m))]
  dsimp
  constructor
  · constructor <;> linarith
  · nlinarith

private lemma channel_spec (a φ m : ℝ) (ha : 0 < a) (hm : 0 ≤ m) :
    ChannelMinimizerSpec a φ m := by
  have hd : ∀ q ∈ Icc 0 m,
      HasDerivAt (channelObjective a φ) (a + φ / (1 + q) ^ 2) q ∧
      HasDerivAt (deriv (channelObjective a φ)) (-2 * φ / (1 + q) ^ 3) q := by
    intro q hq
    have hq' : -1 < q := by linarith [hq.1]
    exact ⟨channel_hasDerivAt a φ q hq', channel_hasDerivAt_deriv a φ q hq'⟩
  by_cases hz : -a ≤ φ
  · have hw : optimalDose a φ m = 0 := by simp [optimalDose, hz]
    unfold ChannelMinimizerSpec
    dsimp only
    rw [hw]
    refine ⟨⟨le_rfl, hm⟩, ?_, fun _ => rfl, ?_, ?_, hd⟩
    · apply channel_minOn a φ m 0 ⟨le_rfl, hm⟩
      intro q hq
      have hc : 0 ≤ a * (1 + q) * (1 + (0 : ℝ)) + φ := by
        nlinarith [mul_nonneg ha.le hq.1]
      exact mul_nonneg (by simpa using hq.1) hc
    · intro hφ
      exact (not_lt_of_ge hz hφ.2).elim
    · intro hφ
      have : m = 0 := by
        nlinarith [mul_nonneg ha.le (sq_nonneg m), mul_nonneg ha.le hm]
      exact this.symm
  · by_cases hmφ : φ ≤ -a * (1 + m) ^ 2
    · have hw : optimalDose a φ m = m := by
        simp only [optimalDose, ite_eq_right hz, ite_eq_left hmφ]
      unfold ChannelMinimizerSpec
      dsimp only
      rw [hw]
      refine ⟨⟨hm, le_rfl⟩, ?_, fun h => (hz h).elim, ?_, fun _ => rfl, hd⟩
      · apply channel_minOn a φ m m ⟨hm, le_rfl⟩
        intro q hq
        have hp : (1 + q) * (1 + m) ≤ (1 + m) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hq.2)
            (by linarith : 0 ≤ 1 + m)]
        have hc : a * (1 + q) * (1 + m) + φ ≤ 0 := by
          nlinarith [mul_le_mul_of_nonneg_left hp ha.le]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hq.2) hc
      · intro hφ
        exact (not_lt_of_ge hmφ hφ.1).elim
    · have hφ : -a * (1 + m) ^ 2 < φ ∧ φ < -a :=
        ⟨lt_of_not_ge hmφ, lt_of_not_ge hz⟩
      obtain ⟨hw, he⟩ := channel_interior a φ m ha hm hφ
      let w := -1 + Real.sqrt (-φ / a)
      change φ = -a * (1 + w) ^ 2 at he
      have hwc : w ∈ Icc 0 m := ⟨hw.1.le, hw.2.le⟩
      have hopt : optimalDose a φ m = w := by
        simp only [optimalDose, ite_eq_right hz, ite_eq_right hmφ, w]
      have hmin : IsMinOn (channelObjective a φ) (Icc 0 m) w := by
        apply channel_minOn a φ m w hwc
        intro q hq
        rw [he]
        have hid : (q - w) * (a * (1 + q) * (1 + w) + -a * (1 + w) ^ 2) =
            a * (q - w) ^ 2 * (1 + w) := by ring
        rw [hid]
        exact mul_nonneg (mul_nonneg ha.le (sq_nonneg _)) (by linarith [hw.1])
      have hsecond : ∀ q ∈ Icc 0 m,
          0 < deriv (deriv (channelObjective a φ)) q := by
        intro q hq
        rw [(hd q hq).2.deriv]
        exact div_pos (by nlinarith [hφ.2]) (pow_pos (by linarith [hq.1]) 3)
      have hconv : StrictConvexOn ℝ (Icc 0 m) (channelObjective a φ) := by
        apply strictConvexOn_of_deriv2_pos' (convex_Icc 0 m)
        · intro q hq
          exact (hd q hq).1.continuousAt.continuousWithinAt
        · exact hsecond
      unfold ChannelMinimizerSpec
      dsimp only
      rw [hopt]
      refine ⟨hwc, hmin, fun h => (hz h).elim, ?_, fun h => (hmφ h).elim, hd⟩
      intro _
      refine ⟨rfl, hw, ?_, hsecond w hwc, hmin.isLocalMinOn, ?_⟩
      · have hzero : a + φ / (1 + w) ^ 2 = 0 := by
          have hn : 1 + w ≠ 0 := by linarith [hw.1]
          rw [he]
          field_simp [hn]
          ring
        exact hzero ▸ (hd w hwc).1
      · intro q hq hlocal
        exact hconv.eq_of_isMinOn
          (IsMinOn.of_isLocalMinOn_of_convexOn hq hlocal hconv.convexOn) hmin hq hwc

/-- Pointwise Hamiltonian minimization for chemotherapy and immunotherapy with
Michaelis–Menten saturation. The model has tumor burden `x`, immune density `y`,
antigen `z`, and dynamics
`x' = ξ*x*(1-x/x∞) - θ*x*y - α*x*u/(1+u)`,
`y' = a*(1-b*x)*y*z + γ - δ*y - κ*y*u/(1+u) + ν*y*v/(1+v)`, and
`z' = σ*x + ψ*x*u/(1+u) - μ*z`.
The running cost is `ℓ(x,y,z) + A*u + B*v`. Consequently,
`C = ℓ(x,y,z) + lamX*(ξ*x*(1-x/x∞)-θ*x*y) +
lamY*(a*(1-b*x)*y*z+γ-δ*y) + lamZ*(σ*x-μ*z)` is independent of the controls,
and the switching potentials are the expressions below.

For a channel with exposure weight `a > 0` and bound `m ≥ 0`, the minimizing
admissible dose is zero for `φ ≥ -a`, `-1 + sqrt(-φ/a)` for
`-a*(1+m)^2 < φ < -a`, and `m` for `φ ≤ -a*(1+m)^2`.
The interior dose is stationary, has strictly positive second derivative,
and is the unique local minimizer on the admissible interval.
The first and second derivatives are `a + φ/(1+w)^2` and `-2*φ/(1+w)^3`.
Each Hamiltonian slice differs from its channel objective by a constant,
so these derivatives are also the corresponding control partial derivatives.
Nonnegative bounds ensure nonempty admissible intervals; zero bounds are allowed.
No sign restriction is imposed on the switching potentials. The claim concerns
minimization at a fixed time, not optimality of an entire treatment schedule.

Sources: Bereket Sitotaw Kidane, Md Samiul Haque Motayed, and Shuo Wang,
"Optimal chemo–immunotherapy scheduling: A hybrid QPSO–SQP approach with
Michaelis–Menten pharmacodynamics", Discrete and Continuous Dynamical Systems - B
38 (2026), 280–302, https://doi.org/10.3934/dcdsb.2026072;
arXiv:2609.11213, https://doi.org/10.48550/arXiv.2609.11213,
Section 2 (model), Section 3, Proposition 1, Appendix A (adjoints), and
Appendix B (interior arcs). Locators refer to the arXiv version. -/
public theorem three_regime_pointwise_minimizers
    (C A B α κ ψ ν x y lamX lamY lamZ uMax vMax : ℝ)
    (hA : 0 < A) (hB : 0 < B) (huMax : 0 ≤ uMax) (hvMax : 0 ≤ vMax) :
    let Φu := -α * x * lamX - κ * y * lamY + ψ * x * lamZ
    let Φv := ν * y * lamY
    let uStar := optimalDose A Φu uMax
    let vStar := optimalDose B Φv vMax
    ChannelMinimizerSpec A Φu uMax ∧
    ChannelMinimizerSpec B Φv vMax ∧
    (uStar, vStar) ∈ (Set.Icc 0 uMax) ×ˢ (Set.Icc 0 vMax) ∧
    IsMinOn (hamiltonian C A B Φu Φv)
      ((Set.Icc 0 uMax) ×ˢ (Set.Icc 0 vMax)) (uStar, vStar)
    := by
  dsimp only
  have hu := channel_spec A (-α * x * lamX - κ * y * lamY + ψ * x * lamZ) uMax hA huMax
  have hv := channel_spec B (ν * y * lamY) vMax hB hvMax
  refine ⟨hu, hv, ⟨hu.1, hv.1⟩, ?_⟩
  intro q hq
  exact add_le_add (add_le_add (le_refl C) (hu.2.1 hq.1)) (hv.2.1 hq.2)

end Domains.Biology.ThreeRegimeDosing
