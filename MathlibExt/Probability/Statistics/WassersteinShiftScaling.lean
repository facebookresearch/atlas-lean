/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MallowsMetric
public import Mathlib.Probability.Independence.Basic

/-!
# The Wasserstein distance under an independent shift and a scaling

Let `p ≥ 1`, let `γ` be real and write `S_γ(t) = γ t`. For Borel probability measures `ρ, ν, μ`
on `ℝ`, scaling `ν` and `μ` by `γ` and then convolving each with `ρ` multiplies their
Wasserstein distance of order `p` by at most `|γ|`:
`W_p(ρ ∗ (S_γ)_# ν, ρ ∗ (S_γ)_# μ) ≤ |γ| W_p(ν, μ)`. For random variables: if `R ∼ ρ` is
independent of `U ∼ ν` and of `V ∼ μ`, then `W_p(Law(R + γ U), Law(R + γ V)) ≤ |γ| W_p(ν, μ)`.
With `γ` a discount factor and `R` a reward, this is the first step of the proof that the
distributional Bellman operator of policy evaluation is a `γ`-contraction (M. G. Bellemare,
W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, ICML 2017,
Appendix B, proof of Lemma 3).

The proof combines the convolution inequality `wasserstein_conv_le`, the scaling identity
`wasserstein_map_smul` and `wasserstein_self`; laws of sums of independent variables are
convolutions (`ProbabilityTheory.IndepFun.map_add_eq_map_conv_map₀`). The distance takes values
in `[0, ∞]`, so no moment assumption is needed.

## Main results

* `wasserstein_indep_shift_scaling_le`: the bound, for laws and for independent random variables.

## Implementation notes

The second bound of `wasserstein_indep_shift_scaling_le` quantifies over probability spaces
`Ω : Type u`, so a use of its first bound alone leaves the universe `u` undetermined:
`(wasserstein_indep_shift_scaling_le hp γ ρ ν μ).1` is rejected for containing universe level
metavariables. The two bounds are therefore also stated on their own, as theorems without
docstrings: `wasserstein_conv_map_mul_le` for laws, and `wasserstein_map_add_mul_le` for random
variables with any laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace MathlibExt.Probability.Statistics.MallowsMetric

universe u

-- The law of `R + γ W`, for `R` independent of `W`, is the convolution of the law of `R` with
-- the law of `γ W`.
private theorem map_add_mul_eq_conv {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {R W : Ω → ℝ} (hR : AEMeasurable R (P : Measure Ω)) (hW : AEMeasurable W (P : Measure Ω))
    (hRW : IndepFun R W (P : Measure Ω)) (γ : ℝ) :
    P.map (fun ω ↦ R ω + γ * W ω) = conv (P.map R) ((P.map W).map (γ * ·)) := by
  apply Subtype.ext
  change (P : Measure Ω).map (R + fun ω ↦ γ * W ω) =
    ((P : Measure Ω).map R) ∗ (((P : Measure Ω).map W).map (γ * ·))
  have hind : IndepFun R (fun ω ↦ γ * W ω) (P : Measure Ω) :=
    hRW.comp measurable_id (measurable_const_mul γ)
  rw [hind.map_add_eq_map_conv_map₀ hR (hW.const_mul γ),
    AEMeasurable.map_map_of_aemeasurable (measurable_const_mul γ).aemeasurable hW]
  rfl

-- The bound for laws: `W_p(ρ ∗ (S_γ)_# ν, ρ ∗ (S_γ)_# μ) ≤ |γ| W_p(ν, μ)`.
theorem wasserstein_conv_map_mul_le {p : ℝ} (hp : 1 ≤ p) (γ : ℝ) (ρ ν μ : ProbabilityMeasure ℝ) :
    wasserstein p (conv ρ (ν.map (γ * ·))) (conv ρ (μ.map (γ * ·))) ≤
      ENNReal.ofReal |γ| * wasserstein p ν μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (wasserstein_conv_le hp ρ ρ (ν.map (γ * ·)) (μ.map (γ * ·))).trans_eq ?_
  rw [wasserstein_self hp0, zero_add, ← Real.eNorm_eq_ofReal_abs]
  exact wasserstein_map_smul hp0 γ ν μ

-- The bound for random variables: if `R` is independent of `U` and of `V`, then
-- `W_p(Law(R + γ U), Law(R + γ V)) ≤ |γ| W_p(Law(U), Law(V))`.
theorem wasserstein_map_add_mul_le {p : ℝ} (hp : 1 ≤ p) (γ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {R U V : Ω → ℝ} (hR : AEMeasurable R (P : Measure Ω))
    (hU : AEMeasurable U (P : Measure Ω)) (hV : AEMeasurable V (P : Measure Ω))
    (hRU : IndepFun R U (P : Measure Ω)) (hRV : IndepFun R V (P : Measure Ω)) :
    wasserstein p (P.map (fun ω ↦ R ω + γ * U ω)) (P.map (fun ω ↦ R ω + γ * V ω)) ≤
      ENNReal.ofReal |γ| * wasserstein p (P.map U) (P.map V) := by
  rw [map_add_mul_eq_conv P hR hU hRU, map_add_mul_eq_conv P hR hV hRV]
  exact wasserstein_conv_map_mul_le hp γ (P.map R) (P.map U) (P.map V)

/-- **Independent shift and scaling by `γ` multiply the Wasserstein distance by at most `|γ|`.**
Let $p \ge 1$ and $\gamma$ be real numbers and $\rho, \nu, \mu$ Borel probability measures on
$\mathbb{R}$. Write $S_\gamma(t) = \gamma t$, $(S_\gamma)_\# \nu$ for the law of $\gamma U$ when
$U \sim \nu$, $*$ for the convolution of probability measures and $W_p$ for the Wasserstein
distance of order $p$, which takes values in $[0, \infty]$. Then
$W_p(\rho * (S_\gamma)_\# \nu, \rho * (S_\gamma)_\# \mu) \le |\gamma| \, W_p(\nu, \mu)$; and, for
every probability space $(\Omega, P)$ and almost everywhere measurable
$R, U, V : \Omega \to \mathbb{R}$ with laws $\rho$, $\nu$ and $\mu$ such that $R$ is independent of
$U$ and $R$ is independent of $V$,
$W_p(\mathrm{Law}(R + \gamma U), \mathrm{Law}(R + \gamma V)) \le |\gamma| \, W_p(\nu, \mu)$.

In Lean, $(S_\gamma)_\# \nu$ is `ν.map (γ * ·)`, the convolution is `conv`, $W_p$ is
`wasserstein p` and the law of $R + \gamma U$ is `P.map (fun ω ↦ R ω + γ * U ω)`. No moment
assumption is made. The product is that of $[0, \infty]$, where $0 \cdot \infty = 0$. For
$0 \le \gamma \le 1$ the factor $|\gamma|$ is $\gamma$. The first bound is also the theorem
`wasserstein_conv_map_mul_le`; the second holds whatever the law of $R$, as the theorem
`wasserstein_map_add_mul_le` states for random variables with any laws.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017 (arXiv:1707.06887v1). Their Section 3.2 states properties (P1),
`d_p(aU, aV) ≤ |a| d_p(U, V)` for a scalar `a`, and (P2), `d_p(A + U, A + V) ≤ d_p(U, V)` for `A`
independent of `U, V`; the first step of their proof of Lemma 3 (Appendix B) displays the second
bound, `d_p(R + γU, R + γV) ≤ γ d_p(U, V)`, for a reward `R` and next-state values in their space
of value distributions with bounded moments, with a discount `γ ∈ [0, 1]`.
J. Gerstenberg, R. Neininger and D. Spiegel, *On solutions of the distributional Bellman
equation*, Electron. Res. Arch. 31(8) (2023) 4459–4483. Their Remark 3 records, attributing it to
Bellemare, Dabney and Munos, that for `p ≥ 1`, `γ ∈ (0, 1)` and rewards with finite `p`-th
moments the operator of their Section 1.2, eq. (1.5), is a `γ`-contraction on `d`-tuples of laws
with finite `p`-th moments for the maximum of the coordinate distances `W_p`. With `d = 1` the
operator is `η ↦ ρ ∗ (S_γ)_# η`, so this is the first bound for such laws and `0 < γ < 1`.
Neither source states the bound for laws without finite `p`-th moments or for `γ` outside
`[0, 1]`. -/
theorem wasserstein_indep_shift_scaling_le {p : ℝ} (hp : 1 ≤ p) (γ : ℝ)
    (ρ ν μ : ProbabilityMeasure ℝ) :
    wasserstein p (conv ρ (ν.map (γ * ·))) (conv ρ (μ.map (γ * ·))) ≤
        ENNReal.ofReal |γ| * wasserstein p ν μ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) {R U V : Ω → ℝ},
        AEMeasurable R (P : Measure Ω) → AEMeasurable U (P : Measure Ω) →
        AEMeasurable V (P : Measure Ω) → IndepFun R U (P : Measure Ω) →
        IndepFun R V (P : Measure Ω) → P.map R = ρ → P.map U = ν → P.map V = μ →
        wasserstein p (P.map (fun ω ↦ R ω + γ * U ω)) (P.map (fun ω ↦ R ω + γ * V ω)) ≤
          ENNReal.ofReal |γ| * wasserstein p ν μ := by
  refine ⟨wasserstein_conv_map_mul_le hp γ ρ ν μ, ?_⟩
  intro Ω _ P R U V hR hU hV hRU hRV _ hν hμ
  rw [← hν, ← hμ]
  exact wasserstein_map_add_mul_le hp γ P hR hU hV hRU hRV

end MathlibExt.Probability.Statistics.MallowsMetric
