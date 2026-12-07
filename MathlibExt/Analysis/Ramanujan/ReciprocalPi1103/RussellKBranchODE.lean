/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.RussellKPullback
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The Russell `K` certificate in the graph parameter `β = x` gives the pulled-back Gauss equation

Compact `β = x` specialisation of `node_of_schwarz` / `RussellK_jets`. For an analytic argument
`A` on the cusp side and a multiplier `N` with `N² · x(1-x) A' = 29 A(1-A)`, `N > 0`, `A' > 0`,
`0 < A < 1` and `A x < x` for small `x > 0`, the vanishing of `RussellK` on the ordinary
`x`-derivatives of `S = A + x`, `U = A x` implies
`(x(1-x) N')' = (3/16)(N - 29 A'/N)` for small `x > 0`.

* `jets_S`, `jets_U`: ordinary derivatives of `S`, `U` are the jet combinations used in
  `RussellK_jets` (for `β = x`: `β' = 1`, `β'' = β''' = 0`).
* `eventually_lt_of_tendsto_div_pow`: `A x / x²⁹ → c` gives `A x < x` for small `x > 0`.
* `branch_ode_of_K`: the main statement.
-/

@[expose] public section

open Filter Topology Set

noncomputable section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Legendre14

/- Ordinary derivatives of `S = A + x` near a point where `A` is analytic nearby. -/
private lemma jets_S {A : ℝ → ℝ} {y : ℝ} (h : ∀ᶠ z in 𝓝 y, AnalyticAt ℝ A z) :
    deriv (fun t => A t + t) y = deriv A y + 1 ∧
    deriv (deriv (fun t => A t + t)) y = deriv (deriv A) y + 0 ∧
    deriv (deriv (deriv (fun t => A t + t))) y = deriv (deriv (deriv A)) y + 0 := by
  have h1 : deriv (fun t => A t + t) =ᶠ[𝓝 y] fun z => deriv A z + 1 :=
    h.mono fun z hz => (hz.differentiableAt.hasDerivAt.fun_add (hasDerivAt_id' z)).deriv
  have hc : deriv (fun z => deriv A z + 1) = deriv (deriv A) := by
    funext z; exact deriv_add_const 1
  have h2 : deriv (deriv (fun t => A t + t)) =ᶠ[𝓝 y] deriv (deriv A) := by
    have := h1.deriv; rwa [hc] at this
  have h3 := h2.deriv
  exact ⟨h1.self_of_nhds, by rw [h2.self_of_nhds, add_zero], by rw [h3.self_of_nhds, add_zero]⟩

/- Ordinary derivatives of `U = A x` near a point where `A` is analytic nearby. -/
private lemma jets_U {A : ℝ → ℝ} {y : ℝ} (h : ∀ᶠ z in 𝓝 y, AnalyticAt ℝ A z) :
    deriv (fun t => A t * t) y = deriv A y * y + A y * 1 ∧
    deriv (deriv (fun t => A t * t)) y =
      deriv (deriv A) y * y + 2 * deriv A y * 1 + A y * 0 ∧
    deriv (deriv (deriv (fun t => A t * t))) y =
      deriv (deriv (deriv A)) y * y + 3 * deriv (deriv A) y * 1 + 3 * deriv A y * 0 + A y * 0 := by
  have h1 : deriv (fun t => A t * t) =ᶠ[𝓝 y] fun z => deriv A z * z + A z * 1 :=
    h.mono fun z hz => (hz.differentiableAt.hasDerivAt.fun_mul (hasDerivAt_id' z)).deriv
  have h2' : deriv (fun z => deriv A z * z + A z * 1) =ᶠ[𝓝 y]
      fun z => deriv (deriv A) z * z + 2 * deriv A z := by
    refine h.mono fun z hz => ?_
    have := (hz.deriv.differentiableAt.hasDerivAt.fun_mul (hasDerivAt_id' z)).fun_add
      (hz.differentiableAt.hasDerivAt.mul_const 1)
    rw [this.deriv]; ring
  have h2 : deriv (deriv (fun t => A t * t)) =ᶠ[𝓝 y]
      fun z => deriv (deriv A) z * z + 2 * deriv A z := h1.deriv.trans h2'
  have h3' : deriv (fun z => deriv (deriv A) z * z + 2 * deriv A z) =ᶠ[𝓝 y]
      fun z => deriv (deriv (deriv A)) z * z + 3 * deriv (deriv A) z := by
    refine h.mono fun z hz => ?_
    have := (hz.deriv.deriv.differentiableAt.hasDerivAt.fun_mul (hasDerivAt_id' z)).fun_add
      (hz.deriv.differentiableAt.hasDerivAt.const_mul 2)
    rw [this.deriv]; ring
  have h3 := h2.deriv.trans h3'
  refine ⟨h1.self_of_nhds, ?_, ?_⟩
  · rw [h2.self_of_nhds]; ring
  · rw [h3.self_of_nhds]; ring

/- A degree-29 cusp lies below the diagonal: `A x / x²⁹ → c` gives `A x < x` for small `x > 0`. -/
lemma eventually_lt_of_tendsto_div_pow {A : ℝ → ℝ} {c : ℝ}
    (hlim : Tendsto (fun t => A t / t ^ 29) (𝓝[>] 0) (𝓝 c)) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), A x < x := by
  have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), A x / x ^ 29 < |c| + 1 :=
    hlim.eventually (gt_mem_nhds (by linarith [le_abs_self c]))
  have hcont : Tendsto (fun x : ℝ => (|c| + 1) * x ^ 28) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun x : ℝ => (|c| + 1) * x ^ 28) := by fun_prop
    simpa using this.tendsto 0
  have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (|c| + 1) * x ^ 28 < 1 :=
    (hcont.eventually (gt_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, h2, self_mem_nhdsWithin] with x hx1 hx2 hx
  have hx' : (0 : ℝ) < x := hx
  have hp : 0 < x ^ 29 := by positivity
  rw [div_lt_iff₀ hp] at hx1
  calc A x < (|c| + 1) * x ^ 29 := hx1
    _ = x * ((|c| + 1) * x ^ 28) := by ring
    _ < x * 1 := mul_lt_mul_of_pos_left hx2 hx'
    _ = x := mul_one x

/- **`K = 0` in the graph parameter gives the pulled-back Gauss equation.** -/
theorem branch_ode_of_K (A N : ℝ → ℝ) (hA : AnalyticAt ℝ A 0)
    (hcond : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < A x ∧ A x < 1 ∧ 0 < deriv A x ∧ 0 < N x ∧
      N x ^ 2 * (x * (1 - x) * deriv A x) = 29 * (A x * (1 - A x)))
    (hlt : ∀ᶠ x in 𝓝[>] (0 : ℝ), A x < x)
    (hK : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      RussellK (A x + x) (A x * x) (deriv (fun t => A t + t) x)
        (deriv (deriv (fun t => A t + t)) x) (deriv (deriv (deriv (fun t => A t + t))) x)
        (deriv (fun t => A t * t) x) (deriv (deriv (fun t => A t * t)) x)
        (deriv (deriv (deriv (fun t => A t * t))) x) = 0) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt (fun t => t * (1 - t) * deriv N t)
      (3 / 16 * (N x - 29 * deriv A x / N x)) x := by
  have han : ∀ᶠ x in 𝓝[>] (0 : ℝ), AnalyticAt ℝ A x :=
    hA.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have hall := ((hcond.and hlt).and hK).and
      (han.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hall
  have G : ∀ y ∈ Ioo (0 : ℝ) b, _ := fun y hy => hsub hy
  -- analyticity near every point of the interval
  have hnear : ∀ y ∈ Ioo (0 : ℝ) b, ∀ᶠ z in 𝓝 y, AnalyticAt ℝ A z := by
    intro y hy
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact (G z hz).2.1
  have hαd0 : ∀ t ∈ Ioo (0 : ℝ) b, HasDerivAt A (deriv A t) t :=
    fun t ht => (G t ht).2.1.differentiableAt.hasDerivAt
  have hαd1 : ∀ t ∈ Ioo (0 : ℝ) b, HasDerivAt (deriv A) (deriv (deriv A) t) t :=
    fun t ht => (G t ht).2.1.deriv.differentiableAt.hasDerivAt
  have hαd2 : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt (deriv (deriv A)) (deriv (deriv (deriv A)) t) t :=
    fun t ht => (G t ht).2.1.deriv.deriv.differentiableAt.hasDerivAt
  have hβd0 : ∀ t ∈ Ioo (0 : ℝ) b, HasDerivAt (fun s : ℝ => s) ((fun _ => (1 : ℝ)) t) t :=
    fun t _ => hasDerivAt_id' t
  have hβd1 : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((fun _ => (0 : ℝ)) t) t :=
    fun t _ => hasDerivAt_const t 1
  have hβd2 : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((fun _ => (0 : ℝ)) t) t :=
    fun t _ => hasDerivAt_const t 0
  have hα : ∀ t ∈ Ioo (0 : ℝ) b, A t ∈ Ioo (0 : ℝ) 1 :=
    fun t ht => ⟨(G t ht).1.1.1.1, (G t ht).1.1.1.2.1⟩
  have hβ : ∀ t ∈ Ioo (0 : ℝ) b, (fun s : ℝ => s) t ∈ Ioo (0 : ℝ) 1 :=
    fun t ht => ⟨ht.1, (G t ht).2.2.2⟩
  have hsgn : ∀ t ∈ Ioo (0 : ℝ) b, 0 < deriv A t * (fun _ => (1 : ℝ)) t := by
    intro t ht; simpa using (G t ht).1.1.1.2.2.1
  have hE : ∀ t ∈ Ioo (0 : ℝ) b, SchwarzE (A t) (deriv A t) (deriv (deriv A) t)
      (deriv (deriv (deriv A)) t) ((fun s : ℝ => s) t) ((fun _ => (1 : ℝ)) t)
      ((fun _ => (0 : ℝ)) t) ((fun _ => (0 : ℝ)) t) = 0 := by
    intro t ht
    have hne : A t ≠ t := ((G t ht).1.1.2).ne
    obtain ⟨s1, s2, s3⟩ := jets_S (hnear t ht)
    obtain ⟨u1, u2, u3⟩ := jets_U (hnear t ht)
    have hk := (G t ht).1.2
    rw [s1, s2, s3, u1, u2, u3] at hk
    exact schwarzE_of_K hne hk
  have H := node_of_schwarz (by norm_num : (0 : ℝ) < 29) A (deriv A) (deriv (deriv A))
    (deriv (deriv (deriv A))) (fun s : ℝ => s) (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ))
    (fun _ => (0 : ℝ)) hα hβ hαd0 hαd1 hαd2 hβd0 hβd1 hβd2 (fun _ _ => one_ne_zero) hsgn hE
  -- `N = √Q` on the interval
  have hNeq : ∀ y ∈ Ioo (0 : ℝ) b,
      N y = √(Qf 29 A (deriv A) (fun s : ℝ => s) (fun _ => (1 : ℝ)) y) := by
    intro y hy
    obtain ⟨⟨⟨⟨hA0, hA1, hAd, hN, hrel⟩, -⟩, -⟩, -, hy1⟩ := G y hy
    have hw : 0 < y * (1 - y) * deriv A y :=
      mul_pos (mul_pos hy.1 (by linarith)) hAd
    have hQ : Qf 29 A (deriv A) (fun s : ℝ => s) (fun _ => (1 : ℝ)) y = N y ^ 2 := by
      unfold Qf
      rw [div_eq_iff hw.ne']
      linear_combination -hrel
    rw [hQ, Real.sqrt_sq hN.le]
  filter_upwards [Ioo_mem_nhdsGT hb] with x hx
  obtain ⟨-, hrel3⟩ := (H x hx).2
  have hNev : N =ᶠ[𝓝 x] fun s => √(Qf 29 A (deriv A) (fun s : ℝ => s) (fun _ => (1 : ℝ)) s) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hNeq y hy
  have hdN : (fun t => t * (1 - t) * deriv N t) =ᶠ[𝓝 x] fun s => s * (1 - s) *
      (Q1f 29 A (deriv A) (deriv (deriv A)) (fun s : ℝ => s) (fun _ => (1 : ℝ))
        (fun _ => (0 : ℝ)) s /
        (2 * √(Qf 29 A (deriv A) (fun s : ℝ => s) (fun _ => (1 : ℝ)) s))) / 1 := by
    filter_upwards [hNev.deriv, Ioo_mem_nhds hx.1 hx.2] with y hy1 hy2
    rw [hy1, ((H y hy2).1).deriv, div_one]
  refine (hrel3.congr_of_eventuallyEq hdN).congr_deriv ?_
  rw [← hNeq x hx, one_mul]

end Legendre14

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
