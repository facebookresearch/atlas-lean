/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.Wronskian
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-! # A Wronskian criterion for a pair of analytic functions -/

public section

open Set Metric Filter
open scoped Topology

namespace MetaMathlibExt

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma wronskian_pair_apply (f g : 𝕜 → 𝕜) (z : 𝕜) :
    wronskian ![f, g] z = f z * deriv g z - deriv f z * g z := by
  simp [wronskian, Matrix.det_fin_two, iteratedDeriv_one]

/-- **Accumulating Wronskian zeros characterize dependent analytic pairs.**
Let $U$ be a connected open subset of $\mathbb R$ or $\mathbb C$, let $a\in U$, and let $f,g$
be analytic on $U$ over the same scalar field. There are zeros of $fg'-f'g$ distinct from $a$
arbitrarily close to $a$ if and only if some scalars $A,B$, not both zero, satisfy
$Af(z)+Bg(z)=0$ for every $z\in U$.

Source: proved here. -/
theorem frequently_wronskian_pair_zero_iff {U : Set 𝕜} (ho : IsOpen U) (hc : IsPreconnected U)
    {a : 𝕜} (ha : a ∈ U) {f g : 𝕜 → 𝕜} (hf : AnalyticOnNhd 𝕜 f U) (hg : AnalyticOnNhd 𝕜 g U) :
    (∃ᶠ z in 𝓝[≠] a, wronskian ![f, g] z = 0) ↔
      ∃ A B : 𝕜, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ z ∈ U, A * f z + B * g z = 0 := by
  constructor
  · intro hz
    have hw : EqOn (fun z => f z * deriv g z - deriv f z * g z) 0 U := by
      have h := (hf.mul hg.deriv).sub (hf.deriv.mul hg)
      apply h.eqOn_zero_of_preconnected_of_frequently_eq_zero hc ha
      simpa only [wronskian_pair_apply, Pi.sub_apply] using hz
    by_cases hzero : ∀ z ∈ U, f z = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, fun z hz => by simp [hzero z hz]⟩
    push Not at hzero
    obtain ⟨x, hx, hx₀⟩ := hzero
    have hU : ∀ᶠ z in 𝓝 x, z ∈ U := ho.mem_nhds hx
    obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff.mp <|
      hU.and ((hf x hx).continuousAt.eventually_ne hx₀)
    have hquot : DifferentiableOn 𝕜 (fun z => g z / f z) (ball x r) := by
      intro z hz
      obtain ⟨hzU, hne⟩ := hB hz
      exact ((hg z hzU).differentiableAt.div (hf z hzU).differentiableAt hne).differentiableWithinAt
    have hder : EqOn (deriv (fun z => g z / f z)) 0 (ball x r) := by
      intro z hz
      obtain ⟨hzU, hn⟩ := hB hz
      rw [deriv_fun_div (hg z hzU).differentiableAt (hf z hzU).differentiableAt hn]
      have he : f z * deriv g z - deriv f z * g z = 0 := hw hzU
      simp only [mul_comm (deriv g z), mul_comm (g z), he, zero_div, Pi.zero_apply]
    obtain ⟨c, hconst⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball x r).isPreconnected hquot hder
    have hloc : g =ᶠ[𝓝 x] fun z => c * f z := by
      filter_upwards [ball_mem_nhds x hr] with z hz
      exact (div_eq_iff (hB hz).2).mp (hconst z hz)
    have hall := hg.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const.mul hf) hc hx hloc
    exact ⟨-c, 1, Or.inr one_ne_zero, fun z hz => by rw [hall hz]; ring⟩
  · rintro ⟨A, B, hAB, he⟩
    have hn : (![A, B] : Fin 2 → 𝕜) ≠ 0 := by
      intro hh
      rcases hAB with h | h
      · exact h (congrFun hh 0)
      · exact h (congrFun hh 1)
    apply Filter.Eventually.frequently
    have hU : ∀ᶠ z in 𝓝 a, z ∈ U := ho.mem_nhds ha
    filter_upwards [hU.filter_mono nhdsWithin_le_nhds] with z hz
    apply wronskian_eq_zero_of_sum_mul_eventuallyEq_zero (c := ![A, B]) _ hn
    · filter_upwards [ho.mem_nhds hz] with v hv
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Pi.zero_apply] using he v hv
    · intro i; fin_cases i
      · exact (hf z hz).contDiffAt
      · exact (hg z hz).contDiffAt

end MetaMathlibExt
