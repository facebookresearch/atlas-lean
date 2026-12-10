/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Dynamics.EquilibriumStability
import Domains.Biology.Ecology.LevinsMetapopulation
import MathlibExt.Analysis.ODE.BarrierDissipation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Monotone.Union

/-!
# Sociality under a beneficial and a costly contagion: the monomorphic model and adaptive dynamics

Individuals meet at a social contact rate `σ`. A good contagion and a bad contagion each follow SIS
dynamics, with per-contact transmission probabilities `p_g`, `p_b` and recovery rates `γ_g`,
`γ_b`, so that their reproduction numbers are `R = σ p_g / γ_g` and `c R`, with the relative
transmissibility `c = p_b γ_g / (p_g γ_b)` (`reproductionNumber`, `relativeTransmissibility`). In
a monomorphic population the prevalences settle at `(1 - 1/R)_+` and `(1 - 1/(c R))_+`
(`monomorphicPrevalence`), and individuals value them through the Cobb–Douglas utility
`U = I^α S^{1-α}` of the prevalence `I` of the good contagion and the fraction `S` susceptible to
the bad one (`cobbDouglasUtility`, `monomorphicUtility`).

## Main definitions

* `optimalSociality α c`: `R_opt = max(1/c, 1/(1 - α))`.
* `rareMutantPrevalence`, `rareMutantSusceptible`, `rareMutantUtility`: the equilibrium of a rare
  mutant with reproduction number `R_m` in a resident population with reproduction number `R_r`.
* `selectionGradient α c R_r`: the derivative of the mutant's log-utility in `R_m` at `R_r`.
* `essSociality α c`: `R_ESS = max(1, 1/c + α/(1 - α))`.

## Implementation notes

The results of this module are undocumented, as the page theorem
`Domains.Biology.Epidemiology.CoupledContagionSociality.socialDilemma_sociality` collects them:

* `isGloballyStable_monomorphicPrevalence`: for `γ > 0` and `R > 0`, `(1 - 1/R)_+` is globally
  stable for the SIS dynamics `I' = γ (R (1 - I) I - I)`, from every positive initial prevalence.
  These dynamics are main's Levins metapopulation model
  (`MathlibExt.Biology.Ecology.LevinsMetapopulation`) with colonization rate `γ R` and extinction
  rate `γ`, whose `extinction_isGloballyStable` and `persistence_isGloballyStable` give the result.
* `monomorphicUtility_lt_of_ne_optimalSociality`: `R_opt` is the unique maximizer of the monomorphic
  utility, through the sign of the derivative of `α log(1 - 1/R) - (1 - α) log R`.
* `selectionGradient_eq`: the selection gradient is `α / R_r²` for `1 < R_r ≤ 1/c` and
  `(α - (1 - α)(R_r - 1/c)) / R_r²` for `R_r > max(1, 1/c)`; hence its sign
  (`selectionGradient_pos_iff`, `selectionGradient_neg_iff`).
* `rareMutantUtility_lt`: if `R* = 1/c + α/(1 - α) > 1`, every mutant `R_m ≥ 0` other than `R*`
  has a strictly lower utility than the resident `R*`. The derivative of the mutant's
  log-utility at `R_m` has the sign of `R* - R_m`, so the source's local ESS is a global strict
  one.
* `optimalSociality_lt_essSociality`, `essSociality_eq_optimalSociality`,
  `essSociality_lt_optimalSociality`: the ordering of `R_ESS` and `R_opt` according to `c`.
* `lt_of_isLocalMax_of_lt_one`, `eq_of_isLocalMax_of_eq_one`, `lt_of_isLocalMax_of_one_lt`: the
  same ordering for an ESS `R* > 1` with `c R* > 1` and every utility `U(I, S)` differentiable at
  `(1 - 1/R*, 1/(c R*))` with `∂U/∂S > 0` there, whose monomorphic utility where both contagions
  spread, `R ↦ U(1 - 1/R, 1/(c R))`, has a positive derivative on `(max(1, 1/c), R_opt)` and a
  negative one on `(R_opt, ∞)`, with a local maximum at `R_opt` or, for `c < 1`,
  `R_opt ≤ max(1, 1/c)`. Where both contagions spread, the derivative of the mutant utility at
  `R_m = R_r` is `(R_r - 1)/R_r` times that of the monomorphic utility plus
  `(1 - c)/(c² R_r³) ∂U/∂S`, the source's Eq. (35).

## References

* D. B. Cooney, D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of
  sociality due to beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670:
  Eqs. (2)–(8), (14)–(27), Table 1, the section "General utility function", Eqs. (29)–(36), and
  Sections B.1 and B.3 of S1 Text.
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace Domains.Biology.Epidemiology.CoupledContagionSociality

open MathlibExt.Dynamics.EquilibriumStability MathlibExt.Analysis.ODE
open MathlibExt.Biology.Ecology

/-! ### The model -/

/-- **Reproduction number of an SIS contagion.** $R = \sigma p / \gamma$ for the social contact rate
$\sigma$, the per-contact transmission probability $p$ and the recovery rate $\gamma$, with
$x / 0 = 0$, so $R = 0$ when $\gamma = 0$.

Source: introduced here, for the reproduction numbers of D. B. Cooney, D. H. Morris, S. A. Levin,
D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and costly
contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (2), which is stated there for the
good and the bad contagion, with positive rates. -/
noncomputable def reproductionNumber (σ p γ : ℝ) : ℝ := σ * p / γ

/-- **Relative transmissibility of the bad contagion.** $c = p_b \gamma_g / (p_g \gamma_b)$ for the
per-contact transmission probabilities $p_g$, $p_b$ and the recovery rates $\gamma_g$, $\gamma_b$ of
the good and the bad contagion, with $x / 0 = 0$, so $c = 0$ when $p_g \gamma_b = 0$.

Source: introduced here, for the relative transmissibility of D. B. Cooney, D. H. Morris,
S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and
costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (3), which is stated there for
positive transmission probabilities and recovery rates. -/
noncomputable def relativeTransmissibility (pg pb γg γb : ℝ) : ℝ := pb * γg / (pg * γb)

-- The bad contagion's reproduction number is `c` times the good contagion's.
theorem reproductionNumber_bad {σ pg pb γg γb : ℝ} (hpg : pg ≠ 0) (hγg : γg ≠ 0) (hγb : γb ≠ 0) :
    reproductionNumber σ pb γb =
      relativeTransmissibility pg pb γg γb * reproductionNumber σ pg γg := by
  unfold reproductionNumber relativeTransmissibility
  field_simp

-- The SIS field `I' = γ (R (1 - I) I - I)` of a monomorphic population.
noncomputable def sisField (γ R I : ℝ) : ℝ := γ * (R * (1 - I) * I - I)

/-- **Monomorphic SIS prevalence.** $(1 - 1/R)_+ = \max(1 - 1/R, 0)$ for a reproduction number $R$,
with $1 / 0 = 0$, so the value is $1$ at $R = 0$.

Source: introduced here, for the equilibrium prevalence of an SIS contagion in a monomorphic
population of D. B. Cooney, D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social
dilemmas of sociality due to beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022),
e1010670, Eq. (5), which is stated there for nonnegative reproduction numbers. -/
noncomputable def monomorphicPrevalence (R : ℝ) : ℝ := max (1 - 1 / R) 0

-- For `0 < R ≤ 1` the monomorphic prevalence is `0`.
theorem monomorphicPrevalence_of_le_one {R : ℝ} (hR : 0 < R) (h : R ≤ 1) :
    monomorphicPrevalence R = 0 := by
  refine max_eq_right ?_
  rw [sub_nonpos, le_div_iff₀ hR]
  linarith

-- For `R ≥ 1` the monomorphic prevalence is `1 - 1/R`.
theorem monomorphicPrevalence_of_one_le {R : ℝ} (h : 1 ≤ R) :
    monomorphicPrevalence R = 1 - 1 / R := by
  refine max_eq_left ?_
  rw [sub_nonneg, div_le_one (by linarith)]
  exact h

-- The monomorphic prevalence is nonnegative.
theorem monomorphicPrevalence_nonneg (R : ℝ) : 0 ≤ monomorphicPrevalence R := le_max_right _ _

-- The monomorphic prevalence is below `1`.
theorem monomorphicPrevalence_lt_one {R : ℝ} (hR : 0 < R) : monomorphicPrevalence R < 1 := by
  have : 0 < 1 / R := by positivity
  exact max_lt (by linarith) one_pos

/-! ### The monomorphic SIS dynamics -/

-- The monomorphic SIS field is the Levins balance `γ R p (1 - p) - γ p`.
private theorem balance_eq_sisField (γ R p : ℝ) :
    LevinsMetapopulation.balance (γ * R) γ p = sisField γ R p := by
  simp only [LevinsMetapopulation.balance, sisField]
  ring

-- The global stability of the monomorphic prevalence for main's Levins solutions.
private theorem isGloballyStable_levins {γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R) :
    IsGloballyStable (LevinsMetapopulation.IsSolution (γ * R) γ) (monomorphicPrevalence R)
      (Ioc 0 1) := by
  rcases le_or_gt R 1 with h | h
  · rw [monomorphicPrevalence_of_le_one hR h]
    obtain ⟨hs, ha⟩ := LevinsMetapopulation.extinction_isGloballyStable (c := γ * R) (e := γ)
      (by positivity) hγ (by nlinarith)
    exact ⟨fun ε hε => let ⟨δ, hδ, H⟩ := hs ε hε
        ⟨δ, hδ, fun p hp h0 => H p hp (Ioc_subset_Icc_self h0)⟩,
      fun p hp h0 => ha p hp (Ioc_subset_Icc_self h0)⟩
  · have hpe : LevinsMetapopulation.persistenceEq (γ * R) γ = monomorphicPrevalence R := by
      rw [monomorphicPrevalence_of_one_le h.le, LevinsMetapopulation.persistenceEq]
      field_simp
    rw [← hpe]
    exact LevinsMetapopulation.persistence_isGloballyStable hγ.le (by nlinarith)

-- **Global stability of the monomorphic prevalence.** For a positive recovery rate and a
-- positive reproduction number `R`, `(1 - 1/R)_+` is Lyapunov stable for the SIS dynamics
-- `I' = γ (R (1 - I) I - I)` and attracts every solution starting in `(0, 1]`. This is main's
-- Levins model with colonization rate `γ R` and extinction rate `γ`.
theorem isGloballyStable_monomorphicPrevalence {γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R) :
    IsGloballyStable (fun I => IsIntegralCurveOn I (fun _ => sisField γ R) (Ici 0))
      (monomorphicPrevalence R) (Ioc 0 1) := by
  obtain ⟨hs, ha⟩ := isGloballyStable_levins hγ hR
  -- a solution on `[0, ∞)` continues linearly to a Levins solution
  have ext : ∀ x : ℝ → ℝ, IsIntegralCurveOn x (fun _ => sisField γ R) (Ici 0) →
      ∃ y : ℝ → ℝ, LevinsMetapopulation.IsSolution (γ * R) γ y ∧ ∀ t, 0 ≤ t → y t = x t := by
    intro x hx
    refine ⟨fun s => if 0 ≤ s then x s else x 0 + s • sisField γ R (x 0), ⟨fun t ht => ?_⟩,
      fun t ht => ite_eq_left ht⟩
    rw [show (if 0 ≤ t then x t else x 0 + t • sisField γ R (x 0)) = x t from ite_eq_left ht,
      balance_eq_sisField]
    exact BarrierDissipation.hasDerivAt_extend (F := fun s => sisField γ R (x s))
      (fun s hs => hx s hs) ht
  refine ⟨fun ε hε => ?_, fun x hx hx0 => ?_⟩
  · obtain ⟨δ, hδ, H⟩ := hs ε hε
    refine ⟨δ, hδ, fun x hx hx0 hd t ht => ?_⟩
    obtain ⟨y, hyS, hyx⟩ := ext x hx
    have := H y hyS (by rw [hyx 0 le_rfl]; exact hx0) (by rw [hyx 0 le_rfl]; exact hd) t ht
    rwa [hyx t ht] at this
  · obtain ⟨y, hyS, hyx⟩ := ext x hx
    refine (ha y hyS (by rw [hyx 0 le_rfl]; exact hx0)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hyx t ht

/-! ### Utility and the social optimum -/

/-- **Cobb–Douglas utility.** $U(I, S) = I^{\alpha} S^{1 - \alpha}$, with weight $\alpha$ on the
first argument. Powers are real powers: $x^y = |x|^y \cos(\pi y)$ for $x < 0$, $0^0 = 1$ and
$0^y = 0$ for $y \ne 0$.

Source: introduced here, for the Cobb–Douglas utility of D. B. Cooney, D. H. Morris, S. A. Levin,
D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and costly
contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (6), which is stated there for
$\alpha \in [0, 1]$, the prevalence $I$ of the good contagion and the fraction $S$ susceptible to
the bad contagion. -/
noncomputable def cobbDouglasUtility (α I S : ℝ) : ℝ := I ^ α * S ^ (1 - α)

/-- **Monomorphic utility.** The Cobb–Douglas utility $(\hat I_g)^{\alpha} (\hat S_b)^{1 - \alpha}$,
where $\hat I_g = (1 - 1/R)_+$ and $\hat S_b = 1 - (1 - 1/(c R))_+$ (`monomorphicPrevalence`, with
$1 / 0 = 0$) for a good-contagion reproduction number $R$ and a relative transmissibility $c$.

Source: introduced here, for the utility $U(R)$ of a monomorphic population of D. B. Cooney,
D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to
beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (7), which is
stated there for nonnegative reproduction numbers and $c > 0$. -/
noncomputable def monomorphicUtility (α c R : ℝ) : ℝ :=
  cobbDouglasUtility α (monomorphicPrevalence R) (1 - monomorphicPrevalence (c * R))

/-- **Socially optimal sociality.** $R_{\mathrm{opt}} = \max(1/c, 1/(1 - \alpha))$ for the weight
$\alpha$ of the good contagion and the relative transmissibility $c$ of the bad contagion, with
$x / 0 = 0$, so $1/c$ is $0$ at $c = 0$ and $1/(1 - \alpha)$ is $0$ at $\alpha = 1$.

Source: introduced here, for the socially optimal reproduction number of D. B. Cooney,
D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to
beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (8), which is
stated there for the Cobb–Douglas utility with $\alpha < 1$ and $c > 0$. -/
noncomputable def optimalSociality (α c : ℝ) : ℝ := max (1 / c) (1 / (1 - α))

-- The log of the monomorphic utility where both contagions spread, up to the constant
-- `-(1 - α) log c`.
private noncomputable def logUtility (α R : ℝ) : ℝ := α * log (1 - 1 / R) - (1 - α) * log R

private theorem hasDerivAt_logUtility (α : ℝ) {R : ℝ} (hR : 1 < R) :
    HasDerivAt (logUtility α) ((1 - (1 - α) * R) / (R * (R - 1))) R := by
  have hR0 : 0 < R := by linarith
  have h1 : 0 < 1 - 1 / R := by rw [sub_pos, div_lt_one hR0]; exact hR
  have hd1 : HasDerivAt (fun R => 1 - 1 / R) (1 / R ^ 2) R := by
    have := ((hasDerivAt_inv hR0.ne').const_sub 1)
    simpa [one_div] using this
  have h := ((hd1.log h1.ne').const_mul α).sub ((hasDerivAt_log hR0.ne').const_mul (1 - α))
  refine h.congr_deriv ?_
  have hR1 : R - 1 ≠ 0 := by linarith
  field_simp
  ring

private theorem logUtility_strictMonoOn {α : ℝ} (hα : α < 1) :
    StrictMonoOn (logUtility α) (Ioc 1 (1 / (1 - α))) := by
  have h1α : 0 < 1 - α := by linarith
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun R => (1 - (1 - α) * R) / (R * (R - 1)))
    (convex_Ioc _ _) (fun R hR =>
    (hasDerivAt_logUtility α hR.1).continuousAt.continuousWithinAt) (fun R hR => ?_)
    (fun R hR => ?_)
  · rw [interior_Ioc] at hR
    exact (hasDerivAt_logUtility α hR.1).hasDerivWithinAt
  · rw [interior_Ioc] at hR
    have hR1 := hR.1
    have : (1 - α) * R < 1 := by
      have := hR.2
      rw [lt_div_iff₀ h1α] at this
      linarith
    apply div_pos (by linarith)
    exact mul_pos (by linarith) (by linarith)

private theorem logUtility_strictAntiOn {α : ℝ} (hα0 : 0 < α) (hα : α < 1) :
    StrictAntiOn (logUtility α) (Ici (1 / (1 - α))) := by
  have h1α : 0 < 1 - α := by linarith
  have hlt : 1 < 1 / (1 - α) := by rw [lt_div_iff₀ h1α]; linarith
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun R => (1 - (1 - α) * R) / (R * (R - 1)))
    (convex_Ici _) (fun R hR =>
    (hasDerivAt_logUtility α (hlt.trans_le hR)).continuousAt.continuousWithinAt) (fun R hR => ?_)
    (fun R hR => ?_)
  · rw [interior_Ici] at hR
    exact (hasDerivAt_logUtility α (hlt.trans hR)).hasDerivWithinAt
  · rw [interior_Ici] at hR
    have hR1 : 1 < R := hlt.trans hR
    have : 1 < (1 - α) * R := by
      have := hR
      rw [mem_Ioi, div_lt_iff₀ h1α] at this
      linarith
    apply div_neg_of_neg_of_pos (by linarith)
    exact mul_pos (by linarith) (by linarith)

private theorem monomorphicUtility_of_le {α c R : ℝ} (hc : 0 < c) (hR1 : 1 < R) (hRc : R ≤ 1 / c) :
    monomorphicUtility α c R = (1 - 1 / R) ^ α := by
  have hcR : c * R ≤ 1 := by rw [le_div_iff₀ hc] at hRc; linarith
  rw [monomorphicUtility, cobbDouglasUtility, monomorphicPrevalence_of_one_le hR1.le,
    monomorphicPrevalence_of_le_one (by positivity) hcR, sub_zero, one_rpow, mul_one]

private theorem monomorphicUtility_of_ge {α c R : ℝ} (hc : 0 < c) (hR1 : 1 < R)
    (hRc : 1 / c ≤ R) :
    monomorphicUtility α c R = exp (logUtility α R - (1 - α) * log c) := by
  have hR0 : 0 < R := by linarith
  have hcR : 1 ≤ c * R := by rw [div_le_iff₀ hc] at hRc; linarith
  have h1 : 0 < 1 - 1 / R := by rw [sub_pos, div_lt_one hR0]; exact hR1
  rw [monomorphicUtility, cobbDouglasUtility, monomorphicPrevalence_of_one_le hR1.le,
    monomorphicPrevalence_of_one_le hcR, sub_sub_cancel, rpow_def_of_pos h1,
    rpow_def_of_pos (by positivity), ← exp_add, logUtility, log_div one_ne_zero (by positivity),
    log_one, log_mul hc.ne' hR0.ne']
  congr 1
  ring

private theorem monomorphicUtility_of_le_one {α c R : ℝ} (hα : 0 < α) (hR0 : 0 < R)
    (hR1 : R ≤ 1) : monomorphicUtility α c R = 0 := by
  rw [monomorphicUtility, cobbDouglasUtility, monomorphicPrevalence_of_le_one hR0 hR1,
    zero_rpow hα.ne', zero_mul]

-- **The social optimum.** For `α ∈ (0, 1)` and `c > 0`, `R_opt` is the unique maximizer of the
-- monomorphic utility over positive reproduction numbers.
theorem monomorphicUtility_lt_of_ne_optimalSociality {α c R : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc : 0 < c) (hR : 0 < R) (hne : R ≠ optimalSociality α c) :
    monomorphicUtility α c R < monomorphicUtility α c (optimalSociality α c) := by
  have h1α : 0 < 1 - α := by linarith
  set Ro := optimalSociality α c with hRo
  have hb : 1 < 1 / (1 - α) := by rw [lt_div_iff₀ h1α]; linarith
  have hRo1 : 1 < Ro := hb.trans_le (le_max_right _ _)
  have hRoc : 1 / c ≤ Ro := le_max_left _ _
  have hUo : monomorphicUtility α c Ro = exp (logUtility α Ro - (1 - α) * log c) :=
    monomorphicUtility_of_ge hc hRo1 hRoc
  -- for `R ≤ 1` the utility vanishes
  rcases le_or_gt R 1 with hR1 | hR1
  · rw [monomorphicUtility_of_le_one hα0 hR hR1, hUo]
    exact exp_pos _
  -- the utility increases strictly on `(1, 1/c]`
  have hlow : ∀ R', 1 < R' → R' < 1 / c → monomorphicUtility α c R' <
      monomorphicUtility α c (1 / c) := by
    intro R' h1 h2
    have hc1 : 1 < 1 / c := h1.trans h2
    rw [monomorphicUtility_of_le hc h1 h2.le, monomorphicUtility_of_le hc hc1 le_rfl]
    have hR'0 : 0 < R' := by linarith
    have h3 : 0 < 1 - 1 / R' := by rw [sub_pos, div_lt_one hR'0]; exact h1
    refine rpow_lt_rpow h3.le ?_ hα0
    have : 1 / (1 / c) < 1 / R' := one_div_lt_one_div_of_lt hR'0 h2
    linarith
  -- comparing through `logUtility`
  have hexp : ∀ R', 1 < R' → 1 / c ≤ R' →
      logUtility α R' < logUtility α Ro →
        monomorphicUtility α c R' < monomorphicUtility α c Ro := by
    intro R' h1 h2 h3
    rw [monomorphicUtility_of_ge hc h1 h2, hUo]
    exact exp_lt_exp.2 (by linarith)
  rcases le_total (1 / c) (1 / (1 - α)) with hcase | hcase
  · -- `R_opt = 1/(1 - α)`
    have hRoe : Ro = 1 / (1 - α) := max_eq_right hcase
    rcases lt_or_ge R (1 / c) with hRc | hRc
    · -- below `1/c`: increase to `1/c`, then compare there
      have hc1 : 1 < 1 / c := hR1.trans hRc
      refine (hlow R hR1 hRc).trans_le ?_
      rcases eq_or_lt_of_le hcase with heq | hlt
      · rw [hRoe, ← heq]
      · refine (hexp (1 / c) hc1 le_rfl ?_).le
        rw [hRoe]
        exact logUtility_strictMonoOn hα1 ⟨hc1, hlt.le⟩ ⟨hb, le_rfl⟩ hlt
    · refine hexp R hR1 hRc ?_
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hRoe] at hlt ⊢
        exact logUtility_strictMonoOn hα1 ⟨hR1, hlt.le⟩ ⟨hb, le_rfl⟩ hlt
      · rw [hRoe] at hgt ⊢
        exact logUtility_strictAntiOn hα0 hα1 (mem_Ici.2 le_rfl) (mem_Ici.2 hgt.le) hgt
  · -- `R_opt = 1/c`
    have hRoe : Ro = 1 / c := max_eq_left hcase
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hRoe] at hlt ⊢
      exact hlow R hR1 hlt
    · refine hexp R hR1 (hRoe ▸ hgt.le) ?_
      rw [hRoe] at hgt ⊢
      exact logUtility_strictAntiOn hα0 hα1 (mem_Ici.2 hcase) (mem_Ici.2 (hcase.trans hgt.le))
        hgt

/-! ### Rare mutants and adaptive dynamics -/

/-- **Prevalence of a rare mutant.** $R_m \Lambda / (1 + R_m \Lambda)$ for $\Lambda = (1 - 1/R_r)_+$
(`monomorphicPrevalence`), with $x / 0 = 0$.

Source: introduced here, for the equilibrium prevalence of the good contagion among rare mutants
with reproduction number $R_m$ in a resident population with reproduction number $R_r$ of
D. B. Cooney, D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of
sociality due to beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670,
Eq. (14), which is stated there for nonnegative reproduction numbers with $R_r > 1$. -/
noncomputable def rareMutantPrevalence (Rm Rr : ℝ) : ℝ :=
  Rm * monomorphicPrevalence Rr / (1 + Rm * monomorphicPrevalence Rr)

/-- **Susceptible fraction of a rare mutant.** $1 / (1 + c R_m \Lambda)$ for
$\Lambda = (1 - 1/(c R_r))_+$ (`monomorphicPrevalence`), with $x / 0 = 0$.

Source: introduced here, for the equilibrium fraction susceptible to the bad contagion among rare
mutants with good-contagion reproduction number $R_m$ in a resident population with reproduction
number $R_r$, for the relative transmissibility $c$, of D. B. Cooney, D. H. Morris, S. A. Levin,
D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and costly
contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (16), which is stated there for
nonnegative reproduction numbers and $c > 0$. -/
noncomputable def rareMutantSusceptible (c Rm Rr : ℝ) : ℝ :=
  1 / (1 + c * Rm * monomorphicPrevalence (c * Rr))

/-- **Utility of a rare mutant.** The Cobb–Douglas utility of `rareMutantPrevalence R_m R_r` and
`rareMutantSusceptible c R_m R_r`.

Source: introduced here, for the utility of rare mutants with reproduction number $R_m$ in a
resident population with reproduction number $R_r$ of D. B. Cooney, D. H. Morris, S. A. Levin,
D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and costly
contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (19), which is stated there for
nonnegative reproduction numbers. -/
noncomputable def rareMutantUtility (α c Rm Rr : ℝ) : ℝ :=
  cobbDouglasUtility α (rareMutantPrevalence Rm Rr) (rareMutantSusceptible c Rm Rr)

/-- **Selection gradient of sociality.** The derivative at $R_m = R_r$ of the logarithm of
`rareMutantUtility α c R_m R_r` as a function of $R_m$, read as $0$ where that derivative does not
exist, with $\log 0 = 0$.

Source: introduced here, for the local selection gradient of D. B. Cooney, D. H. Morris,
S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and
costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (22), which is stated there for
residents with $R_r > 1$. -/
noncomputable def selectionGradient (α c Rr : ℝ) : ℝ :=
  deriv (fun Rm => log (rareMutantUtility α c Rm Rr)) Rr

/-- **Evolutionarily stable sociality.** $R_{\mathrm{ESS}} = \max(1, 1/c + \alpha/(1 - \alpha))$ for
the weight $\alpha$ of the good contagion and the relative transmissibility $c$ of the bad
contagion, with $x / 0 = 0$, so $1/c$ is $0$ at $c = 0$ and $\alpha/(1 - \alpha)$ is $0$ at
$\alpha = 1$.

Source: introduced here, for the evolutionarily stable reproduction number of D. B. Cooney,
D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to
beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (27), which is
stated there for the Cobb–Douglas utility with $\alpha < 1$ and $c > 0$. -/
noncomputable def essSociality (α c : ℝ) : ℝ := max 1 (1 / c + α / (1 - α))

-- The resident's utility: a mutant with the resident's strategy has the monomorphic utility.
theorem rareMutantUtility_self {α c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    rareMutantUtility α c R R = monomorphicUtility α c R := by
  unfold rareMutantUtility monomorphicUtility
  congr 1
  · rcases le_or_gt R 1 with h | h
    · rw [rareMutantPrevalence, monomorphicPrevalence_of_le_one hR h]; simp
    · rw [rareMutantPrevalence, monomorphicPrevalence_of_one_le h.le]
      field_simp
      ring
  · rcases le_or_gt (c * R) 1 with h | h
    · rw [rareMutantSusceptible, monomorphicPrevalence_of_le_one (by positivity) h]; simp
    · rw [rareMutantSusceptible, monomorphicPrevalence_of_one_le h.le]
      field_simp
      ring

-- The mutant log-utility near `R_m > 0`, where both prevalences are positive.
private theorem log_rareMutantUtility {α c Rm Rr : ℝ} (hc : 0 < c) (hRm : 0 < Rm) (hRr : 1 < Rr) :
    log (rareMutantUtility α c Rm Rr) =
      α * (log Rm + log (1 - 1 / Rr) - log (1 + Rm * (1 - 1 / Rr))) -
        (1 - α) * log (1 + c * Rm * monomorphicPrevalence (c * Rr)) := by
  have hRr0 : 0 < Rr := by linarith
  have ha : 0 < 1 - 1 / Rr := by rw [sub_pos, div_lt_one hRr0]; exact hRr
  have hb := monomorphicPrevalence_nonneg (c * Rr)
  have hd1 : 0 < 1 + Rm * (1 - 1 / Rr) := by positivity
  have hd2 : 0 < 1 + c * Rm * monomorphicPrevalence (c * Rr) := by positivity
  rw [rareMutantUtility, cobbDouglasUtility, rareMutantPrevalence, rareMutantSusceptible,
    monomorphicPrevalence_of_one_le hRr.le, log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_rpow (by positivity), log_div (by positivity) hd1.ne',
    log_mul hRm.ne' ha.ne', log_div one_ne_zero hd2.ne', log_one]
  ring

-- **The selection gradient.** For `R_r > 1`, the selection gradient is
-- `(α - (1 - α) (R_r - 1/c)_+) / R_r²`.
theorem selectionGradient_eq {α c Rr : ℝ} (hc : 0 < c) (hRr : 1 < Rr) :
    selectionGradient α c Rr = (α - (1 - α) * max (Rr - 1 / c) 0) / Rr ^ 2 := by
  have hRr0 : 0 < Rr := by linarith
  set a := 1 - 1 / Rr with ha
  have ha0 : 0 < a := by rw [ha, sub_pos, div_lt_one hRr0]; exact hRr
  set b := monomorphicPrevalence (c * Rr) with hb
  have hb0 : 0 ≤ b := monomorphicPrevalence_nonneg _
  have heq : (fun Rm => log (rareMutantUtility α c Rm Rr)) =ᶠ[𝓝 Rr]
      fun Rm => α * (log Rm + log a - log (1 + Rm * a)) - (1 - α) * log (1 + c * Rm * b) := by
    filter_upwards [lt_mem_nhds hRr0] with Rm hRm
    exact log_rareMutantUtility hc hRm hRr
  have hd1 : 0 < 1 + Rr * a := by positivity
  have hd2 : 0 < 1 + c * Rr * b := by positivity
  have hderiv : HasDerivAt
      (fun Rm => α * (log Rm + log a - log (1 + Rm * a)) - (1 - α) * log (1 + c * Rm * b))
      (α * (1 / Rr - a / (1 + Rr * a)) - (1 - α) * (c * b / (1 + c * Rr * b))) Rr := by
    have h1 : HasDerivAt (fun Rm => 1 + Rm * a) a Rr := by
      simpa using ((hasDerivAt_id Rr).mul_const a).const_add 1
    have h2 : HasDerivAt (fun Rm => 1 + c * Rm * b) (c * b) Rr := by
      have := (((hasDerivAt_id Rr).const_mul c).mul_const b).const_add 1
      simpa using this
    have := ((((hasDerivAt_log hRr0.ne').add_const (log a)).sub (h1.log hd1.ne')).const_mul α).sub
      ((h2.log hd2.ne').const_mul (1 - α))
    convert this using 1
    simp only [one_div]
  rw [selectionGradient, heq.deriv_eq, hderiv.deriv]
  have hRa : 1 + Rr * a = Rr := by rw [ha]; field_simp; ring
  rw [hRa]
  rcases le_or_gt (c * Rr) 1 with hcR | hcR
  · have hb' : b = 0 := monomorphicPrevalence_of_le_one (by positivity) hcR
    have : Rr - 1 / c ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hc]; linarith
    rw [hb', max_eq_right this, ha]
    field_simp
    ring
  · have hb' : b = 1 - 1 / (c * Rr) := monomorphicPrevalence_of_one_le hcR.le
    have : 0 ≤ Rr - 1 / c := by
      rw [sub_nonneg, div_le_iff₀ hc]; linarith
    rw [max_eq_left this, hb', ha]
    have hcR0 : 0 < c * Rr := by positivity
    field_simp
    ring

-- The singular strategy `1/c + α/(1 - α)`.
private theorem singular_gt_one_div {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 / c < 1 / c + α / (1 - α) := by
  have : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  linarith

-- **Sign of the selection gradient.** For `R_r > 1`, the selection gradient has the sign of
-- `1/c + α/(1 - α) - R_r`.
theorem selectionGradient_pos_iff {α c Rr : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hRr : 1 < Rr) : 0 < selectionGradient α c Rr ↔ Rr < 1 / c + α / (1 - α) := by
  have h1α : 0 < 1 - α := by linarith
  rw [selectionGradient_eq hc hRr, div_pos_iff_of_pos_right (by positivity)]
  rcases le_total (Rr - 1 / c) 0 with h | h
  · rw [max_eq_right h, mul_zero, sub_zero]
    simp only [hα0, true_iff]
    have := singular_gt_one_div (c := c) hα0 hα1
    linarith
  · rw [max_eq_left h]
    constructor
    · intro hpos
      have : (1 - α) * (Rr - 1 / c) < α := by linarith
      have : Rr - 1 / c < α / (1 - α) := by rw [lt_div_iff₀ h1α]; linarith
      linarith
    · intro hlt
      have : Rr - 1 / c < α / (1 - α) := by linarith
      rw [lt_div_iff₀ h1α] at this
      linarith

-- For `R_r > 1`, the selection gradient is negative exactly above `1/c + α/(1 - α)`.
theorem selectionGradient_neg_iff {α c Rr : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hRr : 1 < Rr) : selectionGradient α c Rr < 0 ↔ 1 / c + α / (1 - α) < Rr := by
  have h1α : 0 < 1 - α := by linarith
  rw [selectionGradient_eq hc hRr, div_neg_iff]
  simp only [show ¬ (Rr ^ 2 < 0) from not_lt.2 (by positivity), and_false, false_or]
  rw [and_iff_left (by positivity)]
  rcases le_total (Rr - 1 / c) 0 with h | h
  · rw [max_eq_right h, mul_zero, sub_zero]
    have := singular_gt_one_div (c := c) hα0 hα1
    constructor
    · intro hneg; linarith
    · intro hlt
      have : Rr - 1 / c < α / (1 - α) := by linarith
      exfalso
      have : 0 < α / (1 - α) := div_pos hα0 h1α
      linarith
  · rw [max_eq_left h]
    constructor
    · intro hneg
      have : α < (1 - α) * (Rr - 1 / c) := by linarith
      have : α / (1 - α) < Rr - 1 / c := by rw [div_lt_iff₀ h1α]; linarith
      linarith
    · intro hlt
      have : α / (1 - α) < Rr - 1 / c := by linarith
      rw [div_lt_iff₀ h1α] at this
      linarith

-- In a resident population at `s = 1/c + α/(1 - α) > 1`, the derivative of the mutant
-- log-utility at `x > 0`, in closed form: it has the sign of `s - x`.
private theorem ess_deriv_eq {α c s x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hs : 1 < s)
    (hsdef : s = 1 / c + α / (1 - α)) (hx : 0 < x) :
    α * (1 / x - (1 - 1 / s) / (1 + x * (1 - 1 / s))) -
        (1 - α) * (c * (1 - 1 / (c * s)) / (1 + c * x * (1 - 1 / (c * s)))) =
      (c * s - 1) / (c * s + c - 1) * ((s - x) * (c * (s - 1) * x + s)) /
        (x * (s + x * (s - 1)) * (s + x * (c * s - 1))) := by
  have h1α : 0 < 1 - α := by linarith
  have hs0 : 0 < s := by linarith
  have hcs : 1 < c * s := by
    have : 0 < c * (α / (1 - α)) := mul_pos hc (div_pos hα0 h1α)
    have h : c * s = 1 + c * (α / (1 - α)) := by rw [hsdef]; field_simp
    linarith
  obtain ⟨D, hD⟩ : ∃ D, D = c * s + c - 1 := ⟨_, rfl⟩
  have hden : 0 < D := by rw [hD]; linarith
  have hαe : α = (c * s - 1) / D := by
    rw [eq_div_iff hden.ne', hD, hsdef]
    field_simp
    ring
  have h1 : (1 : ℝ) - 1 / s = (s - 1) / s := by field_simp
  have h2 : (1 : ℝ) - 1 / (c * s) = (c * s - 1) / (c * s) := by field_simp
  have hA : 0 < s + x * (s - 1) := by nlinarith
  have hB : 0 < s + x * (c * s - 1) := by nlinarith
  rw [← hD, h1, h2, hαe]
  field_simp
  rw [hD]
  ring

-- **The ESS is a global strict optimum against rare mutants.** If `R* = 1/c + α/(1 - α) > 1`, every
-- mutant `R_m ≥ 0` other than `R*` has a strictly lower utility in a resident population at
-- `R*` than the residents.
theorem rareMutantUtility_lt {α c Rm : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hs : 1 < 1 / c + α / (1 - α)) (hRm : 0 ≤ Rm) (hne : Rm ≠ 1 / c + α / (1 - α)) :
    rareMutantUtility α c Rm (1 / c + α / (1 - α)) <
      rareMutantUtility α c (1 / c + α / (1 - α)) (1 / c + α / (1 - α)) := by
  set s := 1 / c + α / (1 - α) with hsdef
  have h1α : 0 < 1 - α := by linarith
  have hs0 : 0 < s := by linarith
  have hcs : 1 < c * s := by
    have := singular_gt_one_div (c := c) hα0 hα1
    rw [← hsdef, div_lt_iff₀ hc] at this
    linarith
  set a := 1 - 1 / s with ha
  have ha0 : 0 < a := by rw [ha, sub_pos, div_lt_one hs0]; exact hs
  set b := 1 - 1 / (c * s) with hb
  have hb0 : 0 < b := by rw [hb, sub_pos, div_lt_one (by positivity)]; exact hcs
  have hbdef : monomorphicPrevalence (c * s) = b := monomorphicPrevalence_of_one_le hcs.le
  -- the log-utility of the mutant as a function of `R_m > 0`
  set g : ℝ → ℝ := fun x => α * (log x + log a - log (1 + x * a)) - (1 - α) * log (1 + c * x * b)
    with hg
  have hlog : ∀ x, 0 < x → log (rareMutantUtility α c x s) = g x := fun x hx => by
    rw [log_rareMutantUtility hc hx hs, hbdef]
  have hUpos : ∀ x, 0 < x → 0 < rareMutantUtility α c x s := by
    intro x hx
    unfold rareMutantUtility cobbDouglasUtility rareMutantPrevalence rareMutantSusceptible
    rw [monomorphicPrevalence_of_one_le hs.le, hbdef]
    have : 0 < 1 + x * (1 - 1 / s) := by positivity
    positivity
  -- its derivative
  set g' : ℝ → ℝ := fun x => α * (1 / x - a / (1 + x * a)) - (1 - α) * (c * b / (1 + c * x * b))
    with hg'
  have hgd : ∀ x, 0 < x → HasDerivAt g (g' x) x := by
    intro x hx
    have hd1 : 0 < 1 + x * a := by positivity
    have hd2 : 0 < 1 + c * x * b := by positivity
    have h1 : HasDerivAt (fun x => 1 + x * a) a x := by
      simpa using ((hasDerivAt_id x).mul_const a).const_add 1
    have h2 : HasDerivAt (fun x => 1 + c * x * b) (c * b) x := by
      simpa using (((hasDerivAt_id x).const_mul c).mul_const b).const_add 1
    have := ((((hasDerivAt_log hx.ne').add_const (log a)).sub (h1.log hd1.ne')).const_mul α).sub
      ((h2.log hd2.ne').const_mul (1 - α))
    refine this.congr_deriv ?_
    simp only [hg', one_div]
  have hsign : ∀ x, 0 < x → (0 < g' x ↔ x < s) ∧ (g' x < 0 ↔ s < x) := by
    intro x hx
    have heq : g' x = (c * s - 1) / (c * s + c - 1) * ((s - x) * (c * (s - 1) * x + s)) /
        (x * (s + x * (s - 1)) * (s + x * (c * s - 1))) := ess_deriv_eq hα0 hα1 hc hs hsdef hx
    have hk : 0 < (c * s - 1) / (c * s + c - 1) := div_pos (by linarith) (by linarith)
    have hP : 0 < c * (s - 1) * x + s := by
      have : 0 < c * (s - 1) * x := by
        have : 0 < s - 1 := by linarith
        positivity
      linarith
    have hD : 0 < x * (s + x * (s - 1)) * (s + x * (c * s - 1)) := by
      have : 0 < s + x * (s - 1) := by nlinarith
      have : 0 < s + x * (c * s - 1) := by nlinarith
      positivity
    rw [heq, mul_div_assoc]
    constructor
    · constructor
      · intro h
        by_contra! hle
        have : (c * s - 1) / (c * s + c - 1) * ((s - x) * (c * (s - 1) * x + s) /
            (x * (s + x * (s - 1)) * (s + x * (c * s - 1)))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hk.le
            (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hP.le)
              hD.le)
        linarith
      · intro h
        exact mul_pos hk (div_pos (mul_pos (by linarith) hP) hD)
    · constructor
      · intro h
        by_contra! hle
        have : 0 ≤ (c * s - 1) / (c * s + c - 1) * ((s - x) * (c * (s - 1) * x + s) /
            (x * (s + x * (s - 1)) * (s + x * (c * s - 1)))) :=
          mul_nonneg hk.le (div_nonneg (mul_nonneg (by linarith) hP.le) hD.le)
        linarith
      · intro h
        exact mul_neg_of_pos_of_neg hk
          (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hP) hD)
  -- monotonicity of `g` on both sides of `s`
  have hmono : StrictMonoOn g (Ioc 0 s) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := g') (convex_Ioc _ _)
      (fun x hx => (hgd x hx.1).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ioc] at hx; exact (hgd x hx.1).hasDerivWithinAt
    · rw [interior_Ioc] at hx; exact ((hsign x hx.1).1).2 hx.2
  have hanti : StrictAntiOn g (Ici s) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := g') (convex_Ici _)
      (fun x hx => (hgd x (hs0.trans_le hx)).continuousAt.continuousWithinAt) (fun x hx => ?_)
      (fun x hx => ?_)
    · rw [interior_Ici] at hx; exact (hgd x (hs0.trans hx)).hasDerivWithinAt
    · rw [interior_Ici] at hx; exact ((hsign x (hs0.trans hx)).2).2 hx
  rcases eq_or_lt_of_le hRm with h0 | hpos
  · -- a mutant without contacts has no good contagion
    rw [← h0]
    have : rareMutantUtility α c 0 s = 0 := by
      simp [rareMutantUtility, cobbDouglasUtility, rareMutantPrevalence, zero_rpow hα0.ne']
    rw [this]
    exact hUpos s hs0
  · have hlt : g Rm < g s := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hmono ⟨hpos, h.le⟩ ⟨hs0, le_rfl⟩ h
      · exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h
    rw [← hlog Rm hpos, ← hlog s hs0] at hlt
    exact (log_lt_log_iff (hUpos Rm hpos) (hUpos s hs0)).1 hlt

/-! ### The ordering of the evolutionarily stable and the socially optimal sociality -/

-- For `c < 1`, `R_opt < R_ESS`.
theorem optimalSociality_lt_essSociality {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc0 : 0 < c)
    (hc : c < 1) : optimalSociality α c < essSociality α c := by
  have h1α : 0 < 1 - α := by linarith
  have hs := singular_gt_one_div (c := c) hα0 hα1
  have hc1 : 1 < 1 / c := by rw [lt_div_iff₀ hc0]; linarith
  have h2 : 1 / (1 - α) < 1 / c + α / (1 - α) := by
    have : 1 / (1 - α) = 1 + α / (1 - α) := by field_simp; ring
    rw [this]; linarith
  exact (max_lt hs h2).trans_le (le_max_right _ _)

-- For `c = 1`, `R_ESS = R_opt`.
theorem essSociality_eq_optimalSociality {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    essSociality α 1 = optimalSociality α 1 := by
  have h1α : 0 < 1 - α := by linarith
  have h : 1 / (1 : ℝ) + α / (1 - α) = 1 / (1 - α) := by field_simp; ring
  have hb : 1 ≤ 1 / (1 - α) := by rw [le_div_iff₀ h1α]; linarith
  rw [essSociality, optimalSociality, h, max_eq_right hb, max_eq_right (by simpa using hb)]

-- For `c > 1`, `R_ESS < R_opt`.
theorem essSociality_lt_optimalSociality {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 1 < c) :
    essSociality α c < optimalSociality α c := by
  have h1α : 0 < 1 - α := by linarith
  have hc0 : 0 < c := by linarith
  have hb : 1 < 1 / (1 - α) := by rw [lt_div_iff₀ h1α]; linarith
  have h2 : 1 / c + α / (1 - α) < 1 / (1 - α) := by
    have : 1 / (1 - α) = 1 + α / (1 - α) := by field_simp; ring
    have hc1 : 1 / c < 1 := by rw [div_lt_one hc0]; exact hc
    rw [this]; linarith
  exact (max_lt hb h2).trans_le (le_max_right _ _)

/-! ### General utilities -/

section General

variable {U : ℝ × ℝ → ℝ} {DU : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {c : ℝ}

-- The monomorphic utility `U(Î_g(R), Ŝ_b(R))` of a general utility where both contagions spread.
noncomputable def generalMonomorphicUtility (U : ℝ × ℝ → ℝ) (c R : ℝ) : ℝ :=
  U (1 - 1 / R, 1 / (c * R))

-- The utility `U(Î_m, Ŝ_m)` of a rare mutant with reproduction number `R_m` in a resident
-- population with reproduction number `R_r`.
noncomputable def generalMutantUtility (U : ℝ × ℝ → ℝ) (c Rm Rr : ℝ) : ℝ :=
  U (rareMutantPrevalence Rm Rr, rareMutantSusceptible c Rm Rr)

-- The derivatives at `R_m = R_r` of the mutant's prevalence and susceptible fraction.
private theorem hasDerivAt_rareMutant {c Rr : ℝ} (hc : 0 < c) (hRr : 1 < Rr) (hcR : 1 < c * Rr) :
    HasDerivAt (fun Rm => (rareMutantPrevalence Rm Rr, rareMutantSusceptible c Rm Rr))
      ((Rr - 1) / Rr ^ 3, -((c * Rr - 1) / (c ^ 2 * Rr ^ 3))) Rr := by
  have hRr0 : 0 < Rr := by linarith
  set a := 1 - 1 / Rr with ha
  have ha0 : 0 < a := by rw [ha, sub_pos, div_lt_one hRr0]; exact hRr
  set b := 1 - 1 / (c * Rr) with hb
  have hb0 : 0 < b := by rw [hb, sub_pos, div_lt_one (by positivity)]; exact hcR
  have hI : ∀ Rm, rareMutantPrevalence Rm Rr = Rm * a / (1 + Rm * a) := fun Rm => by
    rw [rareMutantPrevalence, monomorphicPrevalence_of_one_le hRr.le]
  have hS : ∀ Rm, rareMutantSusceptible c Rm Rr = 1 / (1 + c * Rm * b) := fun Rm => by
    rw [rareMutantSusceptible, monomorphicPrevalence_of_one_le hcR.le]
  simp_rw [hI, hS]
  have hd1 : 0 < 1 + Rr * a := by positivity
  have hd2 : 0 < 1 + c * Rr * b := by positivity
  have h1 : HasDerivAt (fun Rm => Rm * a / (1 + Rm * a)) (a / (1 + Rr * a) ^ 2) Rr := by
    have hn : HasDerivAt (fun Rm => Rm * a) a Rr := by simpa using (hasDerivAt_id Rr).mul_const a
    have hdd : HasDerivAt (fun Rm => 1 + Rm * a) a Rr := hn.const_add 1
    convert hn.div hdd hd1.ne' using 1
    field_simp
    ring
  have h2 : HasDerivAt (fun Rm => 1 / (1 + c * Rm * b)) (-(c * b) / (1 + c * Rr * b) ^ 2) Rr := by
    have hdd : HasDerivAt (fun Rm => 1 + c * Rm * b) (c * b) Rr := by
      simpa using (((hasDerivAt_id Rr).const_mul c).mul_const b).const_add 1
    convert (hasDerivAt_const Rr (1 : ℝ)).div hdd hd2.ne' using 1
    ring
  convert h1.prodMk h2 using 2
  · have : 1 + Rr * a = Rr := by rw [ha]; field_simp; ring
    rw [this, ha]
    field_simp
  · have : 1 + c * Rr * b = c * Rr := by rw [hb]; field_simp; ring
    rw [this, hb]
    field_simp

-- The derivative of the monomorphic utility.
private theorem hasDerivAt_monomorphic {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    HasDerivAt (fun R => (1 - 1 / R, 1 / (c * R))) (1 / R ^ 2, -(1 / (c * R ^ 2))) R := by
  have h1 : HasDerivAt (fun R => 1 - 1 / R) (1 / R ^ 2) R := by
    simpa [one_div] using (hasDerivAt_inv hR.ne').const_sub 1
  have h2 : HasDerivAt (fun R => 1 / (c * R)) (-(1 / (c * R ^ 2))) R := by
    have h := (hasDerivAt_inv hR.ne').const_mul c⁻¹
    have hfun : (fun R => 1 / (c * R)) = fun R => c⁻¹ * R⁻¹ := by
      funext x; rw [one_div, mul_inv]
    rw [hfun]
    refine h.congr_deriv ?_
    field_simp
  exact h1.prodMk h2

-- **Relation of the selection gradient to the social first-order condition.** Where both
-- contagions spread, the derivative of the mutant utility at `R_m = R_r` is
-- `(R_r - 1)/R_r` times the derivative of the monomorphic utility, plus
-- `(1 - c)/(c² R_r³) ∂U/∂S` (the source's Eq. (35)).
private theorem mutant_deriv_eq {Rr : ℝ} (hc : 0 < c) (hRr : 1 < Rr) (hcR : 1 < c * Rr)
    (hU : HasFDerivAt U (DU (1 - 1 / Rr, 1 / (c * Rr))) (1 - 1 / Rr, 1 / (c * Rr))) :
    HasDerivAt (fun Rm => generalMutantUtility U c Rm Rr)
      ((Rr - 1) / Rr * (DU (1 - 1 / Rr, 1 / (c * Rr)) (1 / Rr ^ 2, -(1 / (c * Rr ^ 2)))) +
        (1 - c) / (c ^ 2 * Rr ^ 3) * DU (1 - 1 / Rr, 1 / (c * Rr)) (0, 1)) Rr := by
  have hRr0 : 0 < Rr := by linarith
  have hpt : (rareMutantPrevalence Rr Rr, rareMutantSusceptible c Rr Rr) =
      (1 - 1 / Rr, 1 / (c * Rr)) := by
    rw [rareMutantPrevalence, rareMutantSusceptible, monomorphicPrevalence_of_one_le hRr.le,
      monomorphicPrevalence_of_one_le hcR.le]
    congr 1
    · field_simp; ring
    · field_simp; ring
  have hU' : HasFDerivAt U (DU (1 - 1 / Rr, 1 / (c * Rr)))
      (rareMutantPrevalence Rr Rr, rareMutantSusceptible c Rr Rr) := by rw [hpt]; exact hU
  have h := hU'.comp_hasDerivAt Rr (hasDerivAt_rareMutant hc hRr hcR)
  refine h.congr_deriv ?_
  set L := DU (1 - 1 / Rr, 1 / (c * Rr))
  have hlin : ∀ x y : ℝ, L (x, y) = x * L (1, 0) + y * L (0, 1) := by
    intro x y
    have : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin, hlin (1 / Rr ^ 2)]
  field_simp
  ring

-- The general ordering. Let `U(I, S)` be differentiable with positive partial derivatives, and let
-- the monomorphic utility increase strictly up to `R_opt > max(1, 1/c)` and decrease strictly
-- after it. If `R* > max(1, 1/c)` is an ESS, that is, the mutant utility `R_m ↦ U(Î_m, Ŝ_m)` in a
-- resident population at `R*` has a local maximum at `R_m = R*`, then the derivative of the
-- monomorphic utility at `R*` has the sign of `c - 1`.
private theorem monomorphic_deriv_sign {Rs : ℝ} (hc : 0 < c) (hRs : 1 < Rs) (hcR : 1 < c * Rs)
    (hU : HasFDerivAt U (DU (1 - 1 / Rs, 1 / (c * Rs))) (1 - 1 / Rs, 1 / (c * Rs)))
    (hmax : IsLocalMax (fun Rm => generalMutantUtility U c Rm Rs) Rs) :
    HasDerivAt (fun R => generalMonomorphicUtility U c R)
      (DU (1 - 1 / Rs, 1 / (c * Rs)) (1 / Rs ^ 2, -(1 / (c * Rs ^ 2)))) Rs ∧
    (Rs - 1) / Rs * DU (1 - 1 / Rs, 1 / (c * Rs)) (1 / Rs ^ 2, -(1 / (c * Rs ^ 2))) =
      -((1 - c) / (c ^ 2 * Rs ^ 3) * DU (1 - 1 / Rs, 1 / (c * Rs)) (0, 1)) := by
  have hRs0 : 0 < Rs := by linarith
  refine ⟨hU.comp_hasDerivAt Rs (hasDerivAt_monomorphic hc hRs0), ?_⟩
  have h0 := hmax.hasDerivAt_eq_zero (mutant_deriv_eq hc hRs hcR hU)
  linarith

-- General utilities, `c < 1`: an ESS where both contagions spread lies above `R_opt`.
theorem lt_of_isLocalMax_of_lt_one {Ropt Rs : ℝ} (hc0 : 0 < c) (hc : c < 1) (hRs : 1 < Rs)
    (hcR : 1 < c * Rs)
    (hU : HasFDerivAt U (DU (1 - 1 / Rs, 1 / (c * Rs))) (1 - 1 / Rs, 1 / (c * Rs)))
    (hS : 0 < DU (1 - 1 / Rs, 1 / (c * Rs)) (0, 1))
    (hinc : ∀ R ∈ Ioo (max 1 (1 / c)) Ropt, 0 < deriv (generalMonomorphicUtility U c) R)
    (hmax : IsLocalMax (fun Rm => generalMutantUtility U c Rm Rs) Rs)
    (hopt : IsLocalMax (generalMonomorphicUtility U c) Ropt ∨ Ropt ≤ max 1 (1 / c)) :
    Ropt < Rs := by
  have hRs0 : 0 < Rs := by linarith
  obtain ⟨hd, hrel⟩ := monomorphic_deriv_sign hc0 hRs hcR hU hmax
  set d := DU (1 - 1 / Rs, 1 / (c * Rs)) (1 / Rs ^ 2, -(1 / (c * Rs ^ 2)))
  have hneg : d < 0 := by
    have h1 : 0 < (1 - c) / (c ^ 2 * Rs ^ 3) * DU (1 - 1 / Rs, 1 / (c * Rs)) (0, 1) :=
      mul_pos (div_pos (by linarith) (by positivity)) hS
    have h2 : 0 < (Rs - 1) / Rs := div_pos (by linarith) hRs0
    by_contra! hge
    have := mul_nonneg h2.le hge
    linarith
  by_contra! hle
  have hm : max 1 (1 / c) < Rs := max_lt hRs (by rw [div_lt_iff₀ hc0]; linarith)
  rcases eq_or_lt_of_le hle with heq | hlt
  · rcases hopt with hloc | hle'
    · rw [← heq] at hloc
      have := hloc.hasDerivAt_eq_zero hd
      linarith
    · linarith
  · have := hinc Rs ⟨hm, hlt⟩
    rw [hd.deriv] at this
    linarith

-- General utilities, `c > 1`: an ESS lies below `R_opt`.
theorem lt_of_isLocalMax_of_one_lt {Ropt Rs : ℝ} (hc : 1 < c) (hRs : 1 < Rs)
    (hU : HasFDerivAt U (DU (1 - 1 / Rs, 1 / (c * Rs))) (1 - 1 / Rs, 1 / (c * Rs)))
    (hS : 0 < DU (1 - 1 / Rs, 1 / (c * Rs)) (0, 1))
    (hdec : ∀ R ∈ Ioi Ropt, deriv (generalMonomorphicUtility U c) R < 0)
    (hmax : IsLocalMax (fun Rm => generalMutantUtility U c Rm Rs) Rs)
    (hopt : IsLocalMax (generalMonomorphicUtility U c) Ropt ∨ (c < 1 ∧ Ropt ≤ max 1 (1 / c))) :
    Rs < Ropt := by
  have hc0 : 0 < c := by linarith
  have hRs0 : 0 < Rs := by linarith
  have hcR : 1 < c * Rs := by nlinarith
  obtain ⟨hd, hrel⟩ := monomorphic_deriv_sign hc0 hRs hcR hU hmax
  set d := DU (1 - 1 / Rs, 1 / (c * Rs)) (1 / Rs ^ 2, -(1 / (c * Rs ^ 2)))
  have hpos : 0 < d := by
    have h1 : (1 - c) / (c ^ 2 * Rs ^ 3) * DU (1 - 1 / Rs, 1 / (c * Rs)) (0, 1) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by positivity)) hS
    have h2 : 0 < (Rs - 1) / Rs := div_pos (by linarith) hRs0
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos h2.le hle
    linarith
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rcases hopt with hloc | ⟨hc1, -⟩
    · rw [heq] at hloc
      have := hloc.hasDerivAt_eq_zero hd
      linarith
    · linarith
  · have := hdec Rs hlt
    rw [hd.deriv] at this
    linarith

-- General utilities, `c = 1`: an ESS where the good contagion spreads is `R_opt`.
theorem eq_of_isLocalMax_of_eq_one {Ropt Rs : ℝ} (hRs : 1 < Rs)
    (hU : HasFDerivAt U (DU (1 - 1 / Rs, 1 / (1 * Rs))) (1 - 1 / Rs, 1 / (1 * Rs)))
    (hinc : ∀ R ∈ Ioo 1 Ropt, 0 < deriv (generalMonomorphicUtility U 1) R)
    (hdec : ∀ R ∈ Ioi Ropt, deriv (generalMonomorphicUtility U 1) R < 0)
    (hmax : IsLocalMax (fun Rm => generalMutantUtility U 1 Rm Rs) Rs) :
    Rs = Ropt := by
  have hRs0 : 0 < Rs := by linarith
  obtain ⟨hd, hrel⟩ := monomorphic_deriv_sign one_pos hRs (by linarith) hU hmax
  have hzero : DU (1 - 1 / Rs, 1 / (1 * Rs)) (1 / Rs ^ 2, -(1 / (1 * Rs ^ 2))) = 0 := by
    have h2 : 0 < (Rs - 1) / Rs := div_pos (by linarith) hRs0
    simp only [sub_self, zero_div, zero_mul, neg_zero] at hrel
    rcases mul_eq_zero.1 hrel with h | h
    · linarith
    · exact h
  rcases lt_trichotomy Rs Ropt with hlt | heq | hgt
  · have := hinc Rs ⟨hRs, hlt⟩
    rw [hd.deriv, hzero] at this
    exact absurd this (lt_irrefl 0)
  · exact heq
  · have := hdec Rs hgt
    rw [hd.deriv, hzero] at this
    exact absurd this (lt_irrefl 0)

end General

end Domains.Biology.Epidemiology.CoupledContagionSociality
