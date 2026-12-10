/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A response threshold model of task allocation in a social insect colony

A colony of `N` workers is divided among task groups `i : ι` with proportions `x i`; task `i` has
the demand `D i`, the average internal response threshold `θ i`, the worker mortality `μ i`, the
demand growth `γ i` and the demand reduction efficiency `α i`. New workers are recruited at the
Allee-type rate `r N^s / (b + N^s)`, and workers switch tasks after social contacts with a
probability proportional to the relative stimulus `(D j / θ j) / ∑ k, D k / θ k`. Kang and
Theraulaz write the dynamics as the system

* `N' = N (r N^(s-1) / (b + N^s) - ∑ j, μ j x j)`,
* `x i' = r N^(s-1) / (b + N^s) ((D i / θ i) / Σ - x i) + x i (D i / θ i - ∑ j, x j D j / θ j) / Σ
  - μ i x i + x i ∑ j, μ j x j`, with `Σ = ∑ k, D k / θ k`,
* `D i' = N (γ i - α i x i D i)`,

whose state is `(N, x, D)`. This module defines the model and proves the source's lemma on the
roots of `f(N, μ) = μ (b + N^s) - r N^(s-1)`, whose sign compares the per-capita recruitment
`r N^(s-1) / (b + N^s)` with a mortality `μ`.

## Main definitions

* `ResponseThresholdColony ι`: the parameters of the model.
* `ResponseThresholdColony.colonyField`: the vector field of the model on `ℝ × (ι → ℝ) × (ι → ℝ)`.

## Main results

* `ResponseThresholdColony.exists_alleeRoots`: for `r, b > 0`, `s > 1`, `0 < μ₁ ≤ μₘ` and
  `f(N_c(μₘ), μₘ) < 0`, where `N_c(μ) = r (s - 1) / (μ s)`, each of `f(·, μ₁)` and `f(·, μₘ)` has
  exactly two nonnegative roots `N₁⁻ < N₁⁺` and `Nₘ⁻ < Nₘ⁺`, all positive, and
  `N₁⁻ ≤ Nₘ⁻ < Nₘ⁺ ≤ N₁⁺`, with the outer inequalities strict when `μ₁ < μₘ`.

## Implementation notes

`ResponseThresholdColony.recruitment`, the per-capita recruitment `r N^(s-1) / (b + N^s)`,
`ResponseThresholdColony.alleeGap`, the function `f(N, μ)` with the arguments in the order
`μ, N`, `ResponseThresholdColony.criticalSize`, the size `N_c(μ)` at which `f(·, μ)` is smallest,
`ResponseThresholdColony.totalStimulus`, `ResponseThresholdColony.Positive` (all parameters
positive) and `stateSpace` (`N ≥ 0`, `x` in the simplex, `D ≥ 0`) are undocumented parts of the
statements; powers are real powers (`Real.rpow`). The parameters may be any reals, and the field
reads every division by `0` as `0`: the source's model divides by `Σ = ∑ k, D k / θ k`, which
vanishes when every demand is `0`, and is not defined there. For `b > 0` and `N ≥ 0`,
`f(N, μ) = (b + N^s) (μ - r N^(s-1) / (b + N^s))` (`alleeGap_eq_mul`): `f(N, μ) < 0` exactly when
recruitment exceeds the mortality `μ`.

Let `r, b > 0`, `s > 1` and `μ > 0`. Then `f(·, μ)` decreases on `[0, N_c(μ)]` and increases on
`[N_c(μ), ∞)` (its derivative is `N^(s-2) (μ s N - r (s - 1))`), with `f(0, μ) = μ b > 0` and
`f(r/μ, μ) = μ b > 0`; so when `f(N_c(μ), μ) < 0` it has exactly two nonnegative roots, one in
`(0, N_c(μ))` and one in `(N_c(μ), r/μ)`, and it is negative exactly between them
(`alleeGap_neg_iff`, `alleeGap_pos_of_lt`, `alleeGap_pos_of_gt`). It increases with `μ`, which
orders the roots for two mortalities. Supporting public lemmas: `alleeGap_eq_mul`,
`alleeGap_neg_iff`, `alleeGap_pos_of_lt`, `alleeGap_pos_of_gt`, `alleeGap_eq_zero_iff`,
`recruitment_pos`, `continuousAt_recruitment`, `continuousAt_recruitment_of_nonneg`,
`recruitment_sub_eq`, `lt_recruitment_iff`, `recruitment_lt_of_lt` and `recruitment_lt_of_gt`.

## References

* Y. Kang and G. Theraulaz, *Dynamical models of task organization in social insect colonies*,
  Bull. Math. Biol. 78 (2016) 879–915, <https://doi.org/10.1007/s11538-016-0165-1>; numbering of
  arXiv:1511.04769v1 (the version read): Section 2, Model (2), and Section 3, Lemma 3.1.
-/

@[expose] public section

open Set Filter Topology

namespace Domains.Biology.Ecology.TaskAllocation

/-- **Response threshold colony model.** The parameters of a colony divided among the task groups
$i \in \iota$: the recruitment rate $r$, the half-saturation constant $b$ and the Allee exponent
$s$ of the recruitment rate $r N^s / (b + N^s)$, and, for each task $i$, the worker mortality
$\mu_i$, the average internal response threshold $\theta_i$, the demand growth $\gamma_i$ and the
demand reduction efficiency $\alpha_i$. Any real values are allowed.

Source: introduced here, for the model of Y. Kang and G. Theraulaz (Bull. Math. Biol. 78 (2016)
879–915; numbering of arXiv:1511.04769v1, the version read: Section 2, Model (1) and Model (2)),
which is stated there for $m$ task groups and positive parameters. -/
structure ResponseThresholdColony (ι : Type*) where
  /-- The recruitment rate. -/
  r : ℝ
  /-- The half-saturation constant of recruitment. -/
  b : ℝ
  /-- The Allee exponent of recruitment. -/
  s : ℝ
  /-- The worker mortality in each task. -/
  μ : ι → ℝ
  /-- The average internal response threshold of each task. -/
  θ : ι → ℝ
  /-- The demand growth of each task. -/
  γ : ι → ℝ
  /-- The demand reduction efficiency of each task. -/
  α : ι → ℝ

-- The state space: `N ≥ 0`, `x` in the simplex and `D ≥ 0`.
def stateSpace (ι : Type*) [Fintype ι] : Set (ℝ × (ι → ℝ) × (ι → ℝ)) :=
  {z | 0 ≤ z.1 ∧ (∀ i, 0 ≤ z.2.1 i) ∧ ∑ i, z.2.1 i = 1 ∧ ∀ i, 0 ≤ z.2.2 i}

namespace ResponseThresholdColony

variable {ι : Type*} (P : ResponseThresholdColony ι)

-- The per-capita recruitment `r N^(s-1) / (b + N^s)`.
noncomputable def recruitment (N : ℝ) : ℝ :=
  P.r * N ^ (P.s - 1) / (P.b + N ^ P.s)

-- The total stimulus `Σ = ∑ k, D k / θ k`.
noncomputable def totalStimulus [Fintype ι] (D : ι → ℝ) : ℝ :=
  ∑ k, D k / P.θ k

/-- **Vector field of the response threshold colony model.** At the state $(N, x, D)$, with
$\Sigma = \sum_k D_k / \theta_k$,

$$N' = N \Bigl(\frac{r N^{s-1}}{b + N^s} - \sum_j \mu_j x_j\Bigr),$$

$$x_i' = \frac{r N^{s-1}}{b + N^s} \Bigl(\frac{D_i / \theta_i}{\Sigma} - x_i\Bigr)
  + \frac{x_i \bigl(D_i / \theta_i - \sum_j x_j D_j / \theta_j\bigr)}{\Sigma} - \mu_i x_i
  + x_i \sum_j \mu_j x_j,$$

$$D_i' = N (\gamma_i - \alpha_i x_i D_i).$$

Any real values of the parameters and the state are allowed: every division by $0$ is read as $0$,
and the powers of $N$ are real powers, with $N^y = |N|^y \cos(\pi y)$ for $N < 0$, $0^0 = 1$ and
$0^y = 0$ for $y \ne 0$.

Source: introduced here, for the model of Y. Kang and G. Theraulaz (Bull. Math. Biol. 78 (2016)
879–915; numbering of arXiv:1511.04769v1, the version read: Section 2, Model (2)), which is stated
there for positive parameters, $x$ in the simplex and positive demands. -/
noncomputable def colonyField [Fintype ι] (z : ℝ × (ι → ℝ) × (ι → ℝ)) : ℝ × (ι → ℝ) × (ι → ℝ) :=
  (z.1 * (P.recruitment z.1 - ∑ j, P.μ j * z.2.1 j),
    fun i => P.recruitment z.1 * (z.2.2 i / P.θ i / P.totalStimulus z.2.2 - z.2.1 i) +
      z.2.1 i * (z.2.2 i / P.θ i - ∑ j, z.2.1 j * (z.2.2 j / P.θ j)) / P.totalStimulus z.2.2 -
      P.μ i * z.2.1 i + z.2.1 i * ∑ j, P.μ j * z.2.1 j,
    fun i => z.1 * (P.γ i - P.α i * z.2.1 i * z.2.2 i))

-- All parameters are positive.
def Positive : Prop :=
  0 < P.r ∧ 0 < P.b ∧ 0 < P.s ∧ (∀ i, 0 < P.μ i) ∧ (∀ i, 0 < P.θ i) ∧ (∀ i, 0 < P.γ i) ∧
    ∀ i, 0 < P.α i

-- The function `f(N, μ) = μ (b + N^s) - r N^(s-1)`, with the arguments in the order `μ, N`.
noncomputable def alleeGap (μ N : ℝ) : ℝ :=
  μ * (P.b + N ^ P.s) - P.r * N ^ (P.s - 1)

-- The critical size `N_c(μ) = r (s - 1) / (μ s)`, where `f(·, μ)` is smallest.
noncomputable def criticalSize (μ : ℝ) : ℝ :=
  P.r * (P.s - 1) / (μ * P.s)

variable {P}

/-! ### The function `f(N, μ)` -/

section AlleeGap

theorem alleeGap_eq_mul (hb : 0 < P.b) {μ N : ℝ} (hN : 0 ≤ N) :
    P.alleeGap μ N = (P.b + N ^ P.s) * (μ - P.recruitment N) := by
  have hpos : 0 < P.b + N ^ P.s := by positivity
  rw [alleeGap, recruitment, mul_sub, mul_div_cancel₀ _ hpos.ne', mul_comm]

private theorem alleeGap_zero (hs : 1 < P.s) {μ : ℝ} : P.alleeGap μ 0 = μ * P.b := by
  rw [alleeGap, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  ring

private theorem alleeGap_div (hr : 0 < P.r) {μ : ℝ} (hμ : 0 < μ) :
    P.alleeGap μ (P.r / μ) = μ * P.b := by
  have hpow : (P.r / μ) ^ P.s = (P.r / μ) ^ (P.s - 1) * (P.r / μ) := by
    rw [← Real.rpow_add_one (div_pos hr hμ).ne', sub_add_cancel]
  rw [alleeGap, hpow]
  field_simp
  ring

private theorem continuous_alleeGap (hs : 1 < P.s) (μ : ℝ) :
    ContinuousOn (P.alleeGap μ) (Ici 0) := by
  intro N _
  apply ContinuousAt.continuousWithinAt
  unfold alleeGap
  exact (continuousAt_const.mul (continuousAt_const.add
    (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))))).sub
    (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))))

private theorem hasDerivAt_alleeGap (μ : ℝ) {N : ℝ} (hN : 0 < N) :
    HasDerivAt (P.alleeGap μ)
      (N ^ (P.s - 2) * (μ * P.s * N - P.r * (P.s - 1))) N := by
  have h1 := Real.hasDerivAt_rpow_const (x := N) (p := P.s) (Or.inl hN.ne')
  have h2 := Real.hasDerivAt_rpow_const (x := N) (p := P.s - 1) (Or.inl hN.ne')
  have h := ((h1.const_add P.b).const_mul μ).sub (h2.const_mul P.r)
  have e1 : N ^ (P.s - 1) = N ^ (P.s - 2) * N := by
    rw [show P.s - 1 = (P.s - 2) + 1 by ring, Real.rpow_add_one hN.ne']
  have e2 : N ^ (P.s - 1 - 1) = N ^ (P.s - 2) := by rw [show P.s - 1 - 1 = P.s - 2 by ring]
  convert h using 1
  · rfl
  · rw [e1, e2]
    ring

private theorem criticalSize_pos (hr : 0 < P.r) (hs : 1 < P.s) {μ : ℝ} (hμ : 0 < μ) :
    0 < P.criticalSize μ := by
  unfold criticalSize
  have : 0 < P.s - 1 := by linarith
  have : 0 < P.s := by linarith
  positivity

private theorem criticalSize_lt (hr : 0 < P.r) (hs : 1 < P.s) {μ : ℝ} (hμ : 0 < μ) :
    P.criticalSize μ < P.r / μ := by
  unfold criticalSize
  have hs0 : 0 < P.s := by linarith
  rw [div_lt_div_iff₀ (by positivity) hμ]
  nlinarith [mul_pos hr hμ]

private theorem alleeGap_strictAntiOn (hs : 1 < P.s) {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (P.alleeGap μ) (Icc 0 (P.criticalSize μ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((continuous_alleeGap hs μ).mono fun N hN => hN.1) fun N hN => ?_
  rw [interior_Icc] at hN
  rw [(hasDerivAt_alleeGap μ hN.1).deriv]
  have hlt : μ * P.s * N < P.r * (P.s - 1) := by
    have h2 := hN.2
    unfold criticalSize at h2
    rw [lt_div_iff₀ (mul_pos hμ (by linarith))] at h2
    linarith
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hN.1 _) (by linarith)

private theorem alleeGap_strictMonoOn (hr : 0 < P.r) (hs : 1 < P.s) {μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (P.alleeGap μ) (Ici (P.criticalSize μ)) := by
  have hc := criticalSize_pos hr hs hμ
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    ((continuous_alleeGap hs μ).mono fun N hN => hc.le.trans hN) fun N hN => ?_
  rw [interior_Ici] at hN
  have hN0 : 0 < N := hc.trans hN
  rw [(hasDerivAt_alleeGap μ hN0).deriv]
  have hlt : P.r * (P.s - 1) < μ * P.s * N := by
    have h2 : P.criticalSize μ < N := hN
    unfold criticalSize at h2
    rw [div_lt_iff₀ (mul_pos hμ (by linarith))] at h2
    linarith
  exact mul_pos (Real.rpow_pos_of_pos hN0 _) (by linarith)

-- Two nonnegative roots `N⁻ < N⁺` of `f(·, μ)` lie on either side of `N_c(μ)`.
private theorem lt_criticalSize_of_roots (hr : 0 < P.r) (hs : 1 < P.s) {μ Nm Np : ℝ} (hμ : 0 < μ)
    (hNm : 0 ≤ Nm)
    (hlt : Nm < Np)
    (hfm : P.alleeGap μ Nm = 0) (hfp : P.alleeGap μ Np = 0) :
    Nm < P.criticalSize μ ∧ P.criticalSize μ < Np := by
  have hanti := alleeGap_strictAntiOn hs hμ
  have hmono := alleeGap_strictMonoOn hr hs hμ
  constructor
  · by_contra h
    push Not at h
    exact absurd (hmono.injOn h (h.trans hlt.le) (hfm.trans hfp.symm)) hlt.ne
  · by_contra h
    push Not at h
    exact absurd (hanti.injOn ⟨hNm, hlt.le.trans h⟩ ⟨hNm.trans hlt.le, h⟩ (hfm.trans hfp.symm))
      hlt.ne

-- Between two nonnegative roots `N⁻ < N⁺`, `f(·, μ)` is negative, and only there.
theorem alleeGap_neg_iff (hr : 0 < P.r) (hs : 1 < P.s) {μ Nm Np : ℝ} (hμ : 0 < μ) (hNm : 0 ≤ Nm)
    (hlt : Nm < Np)
    (hfm : P.alleeGap μ Nm = 0) (hfp : P.alleeGap μ Np = 0) {N : ℝ} (hN : 0 ≤ N) :
    P.alleeGap μ N < 0 ↔ Nm < N ∧ N < Np := by
  obtain ⟨h1, h2⟩ := lt_criticalSize_of_roots hr hs hμ hNm hlt hfm hfp
  have hanti := alleeGap_strictAntiOn hs hμ
  have hmono := alleeGap_strictMonoOn hr hs hμ
  constructor
  · intro hneg
    refine ⟨?_, ?_⟩
    · by_contra h
      push Not at h
      have := hanti.antitoneOn ⟨hN, h.trans h1.le⟩ ⟨hNm, h1.le⟩ h
      linarith
    · by_contra h
      push Not at h
      have := hmono.monotoneOn (show P.criticalSize μ ≤ Np from h2.le)
        (show P.criticalSize μ ≤ N from h2.le.trans h) h
      linarith
  · rintro ⟨hl, hu⟩
    rcases le_total N (P.criticalSize μ) with hc | hc
    · have := hanti ⟨hNm, h1.le⟩ ⟨hN, hc⟩ hl
      linarith
    · have := hmono (show P.criticalSize μ ≤ N from hc) (show P.criticalSize μ ≤ Np from h2.le) hu
      linarith

-- Below the smaller of two nonnegative roots, `f(·, μ)` is positive.
theorem alleeGap_pos_of_lt (hr : 0 < P.r) (hs : 1 < P.s) {μ Nm Np : ℝ} (hμ : 0 < μ) (hNm : 0 ≤ Nm)
    (hlt : Nm < Np)
    (hfm : P.alleeGap μ Nm = 0) (hfp : P.alleeGap μ Np = 0) {N : ℝ} (hN : 0 ≤ N)
    (hNN : N < Nm) : 0 < P.alleeGap μ N := by
  obtain ⟨h1, -⟩ := lt_criticalSize_of_roots hr hs hμ hNm hlt hfm hfp
  have := alleeGap_strictAntiOn hs hμ ⟨hN, hNN.le.trans h1.le⟩ ⟨hNm, h1.le⟩ hNN
  linarith

-- Above the larger of two nonnegative roots, `f(·, μ)` is positive.
theorem alleeGap_pos_of_gt (hr : 0 < P.r) (hs : 1 < P.s) {μ Nm Np : ℝ} (hμ : 0 < μ) (hNm : 0 ≤ Nm)
    (hlt : Nm < Np)
    (hfm : P.alleeGap μ Nm = 0) (hfp : P.alleeGap μ Np = 0) {N : ℝ} (hNN : Np < N) :
    0 < P.alleeGap μ N := by
  obtain ⟨-, h2⟩ := lt_criticalSize_of_roots hr hs hμ hNm hlt hfm hfp
  have := alleeGap_strictMonoOn hr hs hμ (show P.criticalSize μ ≤ Np from h2.le)
    (show P.criticalSize μ ≤ N from h2.le.trans hNN.le) hNN
  linarith

-- Two nonnegative roots `N⁻ < N⁺` of `f(·, μ)` are its only nonnegative roots.
theorem alleeGap_eq_zero_iff (hr : 0 < P.r) (hs : 1 < P.s) {μ Nm Np : ℝ} (hμ : 0 < μ) (hNm : 0 ≤ Nm)
    (hlt : Nm < Np)
    (hfm : P.alleeGap μ Nm = 0) (hfp : P.alleeGap μ Np = 0) {N : ℝ} (hN : 0 ≤ N) :
    P.alleeGap μ N = 0 ↔ N = Nm ∨ N = Np := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    rcases lt_or_gt_of_ne hne.1 with h | h
    · linarith [alleeGap_pos_of_lt hr hs hμ hNm hlt hfm hfp hN h]
    · rcases lt_or_gt_of_ne hne.2 with h' | h'
      · linarith [(alleeGap_neg_iff hr hs hμ hNm hlt hfm hfp hN).2 ⟨h, h'⟩]
      · linarith [alleeGap_pos_of_gt hr hs hμ hNm hlt hfm hfp h']
  · rintro (rfl | rfl)
    · exact hfm
    · exact hfp

-- When `f(N_c(μ), μ) < 0`, `f(·, μ)` has two nonnegative roots, on either side of `N_c(μ)`.
private theorem exists_roots (hr : 0 < P.r) (hb : 0 < P.b) (hs : 1 < P.s) {μ : ℝ} (hμ : 0 < μ)
    (hneg : P.alleeGap μ (P.criticalSize μ) < 0) :
    ∃ Nm Np, 0 < Nm ∧ Nm < Np ∧ P.alleeGap μ Nm = 0 ∧ P.alleeGap μ Np = 0 := by
  have hc := criticalSize_pos hr hs hμ
  have hcr := criticalSize_lt hr hs hμ
  have hcont := continuous_alleeGap hs (P := P) μ
  have h0 : 0 < P.alleeGap μ 0 := by rw [alleeGap_zero hs]; positivity
  have hrμ : 0 < P.alleeGap μ (P.r / μ) := by rw [alleeGap_div hr hμ]; positivity
  obtain ⟨Nm, ⟨hNm0, hNmc⟩, hfm⟩ : ∃ N ∈ Ioo 0 (P.criticalSize μ), P.alleeGap μ N = 0 :=
    intermediate_value_Ioo' hc.le (hcont.mono Icc_subset_Ici_self) ⟨hneg, h0⟩
  obtain ⟨Np, ⟨hNpc, -⟩, hfp⟩ : ∃ N ∈ Ioo (P.criticalSize μ) (P.r / μ), P.alleeGap μ N = 0 :=
    intermediate_value_Ioo hcr.le (hcont.mono fun N hN => hc.le.trans hN.1) ⟨hneg, hrμ⟩
  exact ⟨Nm, Np, hNm0, hNmc.trans hNpc, hfm, hfp⟩

-- `f(N, μ)` increases with `μ`.
private theorem alleeGap_lt_alleeGap (hb : 0 < P.b) {μ μ' N : ℝ} (hμ : μ < μ') (hN : 0 ≤ N) :
    P.alleeGap μ N < P.alleeGap μ' N := by
  unfold alleeGap
  have : 0 < P.b + N ^ P.s := by positivity
  nlinarith

theorem recruitment_pos (hP : P.Positive) {N : ℝ} (hN : 0 < N) : 0 < P.recruitment N := by
  obtain ⟨hr, hb, hs, -⟩ := hP
  unfold recruitment
  have := Real.rpow_pos_of_pos hN (P.s - 1)
  have := Real.rpow_pos_of_pos hN P.s
  positivity

theorem continuousAt_recruitment (hP : P.Positive) {N : ℝ} (hN : 0 < N) :
    ContinuousAt P.recruitment N := by
  obtain ⟨hr, hb, hs, -⟩ := hP
  unfold recruitment
  have := Real.rpow_pos_of_pos hN P.s
  exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hN.ne'))).div
    (continuousAt_const.add (Real.continuousAt_rpow_const _ _ (Or.inl hN.ne'))) (by positivity)

theorem continuousAt_recruitment_of_nonneg (hP : P.Positive) (hs : 1 < P.s) {N : ℝ}
    (hN : 0 ≤ N) : ContinuousAt P.recruitment N := by
  obtain ⟨hr, hb, hs0, -⟩ := hP
  unfold recruitment
  have := Real.rpow_nonneg hN P.s
  exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith)))).div
    (continuousAt_const.add (Real.continuousAt_rpow_const _ _ (Or.inr hs0.le))) (by positivity)

-- For `N ≥ 0`, `r N^(s-1) / (b + N^s) - μ = -f(N, μ) / (b + N^s)`.
theorem recruitment_sub_eq (hP : P.Positive) {μ N : ℝ} (hN : 0 ≤ N) :
    P.recruitment N - μ = -(P.alleeGap μ N / (P.b + N ^ P.s)) := by
  obtain ⟨hr, hb, hs, -⟩ := hP
  have hpos : 0 < P.b + N ^ P.s := by have := Real.rpow_nonneg hN P.s; linarith
  rw [alleeGap_eq_mul hb hN, mul_div_cancel_left₀ _ hpos.ne']
  ring

-- Recruitment exceeds the mortality `μ` exactly between the two roots of `f(·, μ)`.
theorem lt_recruitment_iff (hP : P.Positive) (hs : 1 < P.s) {μ Nm Np : ℝ} (hμ : 0 < μ)
    (hNm : 0 ≤ Nm) (hlt : Nm < Np) (hfm : P.alleeGap μ Nm = 0) (hfp : P.alleeGap μ Np = 0)
    {N : ℝ} (hN : 0 ≤ N) : μ < P.recruitment N ↔ Nm < N ∧ N < Np := by
  have hP' := hP
  obtain ⟨hr, hb, -⟩ := hP'
  rw [← alleeGap_neg_iff hr hs hμ hNm hlt hfm hfp hN, ← sub_pos, recruitment_sub_eq hP hN,
    neg_pos]
  have : 0 < P.b + N ^ P.s := by have := Real.rpow_nonneg hN P.s; linarith
  exact ⟨fun h => by
    by_contra hc
    push Not at hc
    exact absurd h (not_lt.2 (div_nonneg hc this.le)), fun h => div_neg_of_neg_of_pos h this⟩

-- Below the smaller root of `f(·, μ)`, recruitment is less than the mortality `μ`.
theorem recruitment_lt_of_lt (hP : P.Positive) (hs : 1 < P.s) {μ Nm Np : ℝ} (hμ : 0 < μ)
    (hNm : 0 ≤ Nm) (hlt : Nm < Np) (hfm : P.alleeGap μ Nm = 0) (hfp : P.alleeGap μ Np = 0)
    {N : ℝ} (hN : 0 ≤ N) (hNN : N < Nm) : P.recruitment N < μ := by
  have hP' := hP
  obtain ⟨hr, hb, -⟩ := hP'
  have hf := alleeGap_pos_of_lt hr hs hμ hNm hlt hfm hfp hN hNN
  have h := recruitment_sub_eq hP (μ := μ) hN
  have : 0 < P.b + N ^ P.s := by have := Real.rpow_nonneg hN P.s; linarith
  have : 0 < P.alleeGap μ N / (P.b + N ^ P.s) := div_pos hf this
  linarith

-- Above the larger root of `f(·, μ)`, recruitment is less than the mortality `μ`.
theorem recruitment_lt_of_gt (hP : P.Positive) (hs : 1 < P.s) {μ Nm Np : ℝ} (hμ : 0 < μ)
    (hNm : 0 ≤ Nm) (hlt : Nm < Np) (hfm : P.alleeGap μ Nm = 0) (hfp : P.alleeGap μ Np = 0)
    {N : ℝ} (hNN : Np < N) : P.recruitment N < μ := by
  have hP' := hP
  obtain ⟨hr, hb, -⟩ := hP'
  have hN : 0 ≤ N := hNm.trans (hlt.le.trans hNN.le)
  have hf := alleeGap_pos_of_gt hr hs hμ hNm hlt hfm hfp hNN
  have h := recruitment_sub_eq hP (μ := μ) hN
  have : 0 < P.b + N ^ P.s := by have := Real.rpow_nonneg hN P.s; linarith
  have : 0 < P.alleeGap μ N / (P.b + N ^ P.s) := div_pos hf this
  linarith

end AlleeGap

/-- **Roots of `f(N, μ)`.** Let `r, b > 0`, `s > 1` and `0 < μ₁ ≤ μₘ`, and let
`f(N, μ) = μ (b + N^s) - r N^(s-1)` and `N_c(μ) = r (s - 1) / (μ s)`. If
`f(N_c(μₘ), μₘ) < 0`, then `f(·, μ₁)` and `f(·, μₘ)` each have exactly two nonnegative roots,
`N₁⁻ < N₁⁺` and `Nₘ⁻ < Nₘ⁺`, all positive, with `N₁⁻ ≤ Nₘ⁻ < Nₘ⁺ ≤ N₁⁺`; when `μ₁ < μₘ` the
outer inequalities are strict.

Source's version: Lemma 3.1 states `N₁⁻ < Nₘ⁻ < Nₘ⁺ ≤ N₁⁺` for every `μ₁ ≤ μₘ`, with the first
inequality strict also when `μ₁ = μₘ`, and places the roots on either side of
`N_c(μ₁)` and `N_c(μₘ)`; it does not state that they are the only nonnegative roots.

Source: Y. Kang and G. Theraulaz, Bull. Math. Biol. 78 (2016) 879–915, numbering of
arXiv:1511.04769v1 (the version read): Section 3, Lemma 3.1. -/
theorem exists_alleeRoots (hr : 0 < P.r) (hb : 0 < P.b) (hs : 1 < P.s) {μ₁ μₘ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μₘ) (hneg : P.alleeGap μₘ (P.criticalSize μₘ) < 0) :
    ∃ N₁m N₁p Nmm Nmp : ℝ, 0 < N₁m ∧
      P.alleeGap μ₁ N₁m = 0 ∧ P.alleeGap μ₁ N₁p = 0 ∧
      P.alleeGap μₘ Nmm = 0 ∧ P.alleeGap μₘ Nmp = 0 ∧
      N₁m ≤ Nmm ∧ Nmm < Nmp ∧ Nmp ≤ N₁p ∧ (μ₁ < μₘ → N₁m < Nmm ∧ Nmp < N₁p) ∧
      (∀ N, 0 ≤ N → P.alleeGap μ₁ N = 0 → N = N₁m ∨ N = N₁p) ∧
      (∀ N, 0 ≤ N → P.alleeGap μₘ N = 0 → N = Nmm ∨ N = Nmp) := by
  have hμₘ : 0 < μₘ := hμ₁.trans_le hμ
  obtain ⟨Nmm, Nmp, hNmm, hmlt, hfmm, hfmp⟩ := exists_roots hr hb hs hμₘ hneg
  -- `f(N_c(μ₁), μ₁) ≤ f(N_c(μₘ), μ₁) ≤ f(N_c(μₘ), μₘ) < 0`
  have hneg₁ : P.alleeGap μ₁ (P.criticalSize μ₁) < 0 := by
    have hc₁ := criticalSize_pos hr hs hμ₁
    have hcₘ := criticalSize_pos hr hs hμₘ
    have hmin : P.alleeGap μ₁ (P.criticalSize μ₁) ≤ P.alleeGap μ₁ (P.criticalSize μₘ) := by
      rcases le_total (P.criticalSize μₘ) (P.criticalSize μ₁) with h | h
      · exact (alleeGap_strictAntiOn hs hμ₁).antitoneOn ⟨hcₘ.le, h⟩ ⟨hc₁.le, le_rfl⟩ h
      · exact (alleeGap_strictMonoOn hr hs hμ₁).monotoneOn (show P.criticalSize μ₁ ≤ _ from le_rfl)
          (show P.criticalSize μ₁ ≤ _ from h) h
    have hle : P.alleeGap μ₁ (P.criticalSize μₘ) ≤ P.alleeGap μₘ (P.criticalSize μₘ) := by
      rcases eq_or_lt_of_le hμ with h | h
      · rw [h]
      · exact (alleeGap_lt_alleeGap hb h hcₘ.le).le
    linarith
  obtain ⟨N₁m, N₁p, hN₁m, h1lt, hf1m, hf1p⟩ := exists_roots hr hb hs hμ₁ hneg₁
  -- the roots for `μₘ` lie where `f(·, μ₁) ≤ 0`
  have hin : ∀ N, 0 ≤ N → P.alleeGap μₘ N = 0 → N₁m ≤ N ∧ N ≤ N₁p ∧
      (μ₁ < μₘ → N₁m < N ∧ N < N₁p) := by
    intro N hN hfN
    have hle : P.alleeGap μ₁ N ≤ 0 := by
      rcases eq_or_lt_of_le hμ with h | h
      · rw [h]; exact hfN.le
      · exact (alleeGap_lt_alleeGap hb h hN).le.trans hfN.le
    have key : ∀ h : μ₁ < μₘ, N₁m < N ∧ N < N₁p := fun h =>
      (alleeGap_neg_iff hr hs hμ₁ hN₁m.le h1lt hf1m hf1p hN).1
        ((alleeGap_lt_alleeGap hb h hN).trans_le hfN.le)
    refine ⟨?_, ?_, key⟩
    · by_contra hlt
      push Not at hlt
      linarith [alleeGap_pos_of_lt hr hs hμ₁ hN₁m.le h1lt hf1m hf1p hN hlt]
    · by_contra hlt
      push Not at hlt
      linarith [alleeGap_pos_of_gt hr hs hμ₁ hN₁m.le h1lt hf1m hf1p hlt]
  obtain ⟨hA, -, hA'⟩ := hin Nmm hNmm.le hfmm
  obtain ⟨-, hB, hB'⟩ := hin Nmp (hNmm.le.trans hmlt.le) hfmp
  refine ⟨N₁m, N₁p, Nmm, Nmp, hN₁m, hf1m, hf1p, hfmm, hfmp, hA, hmlt, hB,
    fun h => ⟨(hA' h).1, (hB' h).2⟩, fun N hN hf => ?_, fun N hN hf => ?_⟩
  · exact (alleeGap_eq_zero_iff hr hs hμ₁ hN₁m.le h1lt hf1m hf1p hN).1 hf
  · exact (alleeGap_eq_zero_iff hr hs hμₘ hNmm.le hmlt hfmm hfmp hN).1 hf

end ResponseThresholdColony

end Domains.Biology.Ecology.TaskAllocation
