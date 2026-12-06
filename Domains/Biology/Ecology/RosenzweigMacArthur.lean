/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SEIRGlobalStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import MathlibExt.Analysis.ODE.ThresholdBarrier
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The Rosenzweig–MacArthur predator–prey model: predator extinction and convergence to coexistence

Prey `S` with logistic growth rate `γ` and carrying capacity `K`, and predators `x` with a Holling
type II (Monod) functional response of maximal rate `m` and half-saturation constant `a`, yield `y`
and death rate `D₀`, all positive (`Params`), evolve by

  `S' = γ S (1 - S / K) - (m / y) x S / (a + S)`,   `x' = x (m S / (a + S) - D₀)`

(`Params.field`, `Params.IsSolution`). For `m > D₀`, the break-even prey density is
`λ = a / (m / D₀ - 1)` (`Params.lam`), the prey density at which the predator's per-capita growth
rate `m S / (a + S) - D₀` vanishes, and for `m > D₀` and `λ < K` the point `(λ, x*)` with
`x* = (γ y / m) (1 - λ / K) (a + λ)` is the coexistence equilibrium (`Params.coexistenceEq`).
This module proves the convergence statements of cases (i) and (ii) of the global behaviour that
Cheng (1981, §1) lists among the results of Hsu, Hubbell and Waltman (1978): if `m ≤ D₀`, or
`m > D₀` and `K ≤ λ`, every solution on `[0, ∞)` with positive initial densities converges to the
predator-free equilibrium `(K, 0)`; if `m > D₀` and `λ < K ≤ a + 2λ`, every such solution converges
to the coexistence equilibrium `(λ, x*)`.

## Main definitions

* `Params`: the parameters `γ, K, m, a, y, D₀ > 0`.
* `Params.field`, `Params.IsSolution`: the vector field and its solutions on `[0, ∞)`.
* `Params.lam`, `Params.coexistenceEq`: the break-even prey density `λ` and the point `(λ, x*)`.

## Main results

* `Params.tendsto_preyOnly`: **case (i), predator extinction**. If `m ≤ D₀`, or `m > D₀` and
  `K ≤ λ`, every solution on `[0, ∞)` with `S(0) > 0` and `x(0) > 0` converges to `(K, 0)`.
* `Params.tendsto_coexistenceEq`: **case (ii), convergence to the coexistence equilibrium at or
  below the Hopf threshold**. If
  `m > D₀` and `λ < K ≤ a + 2λ`, both coordinates of `(λ, x*)` are positive and every solution on
  `[0, ∞)` with `S(0) > 0` and `x(0) > 0` converges to `(λ, x*)`.

## Implementation notes

`preyOnlyLyapunov` is the function `V(S, x) = a / (a + K) · g(K, S) + x / y`, built on the
Volterra function `g(K, S) = S - K - K log (S / K)`
(`MathlibExt.Biology.Epidemiology.SEIRVital.volterra`); `V` is nonnegative at positive densities
(`SEIRVital.volterra_nonneg`). Along a solution, at a time with a positive prey density, its
derivative is `-γ a (S - K)² / (K (a + K)) + (x / y) (m K / (a + K) - D₀)`
(`IsSolution.hasDerivAt_preyOnlyLyapunov`, from `SEIRVital.hasDerivAt_volterra`). Under the
hypothesis of case (i), `m K / (a + K) ≤ D₀` (`rate_le_of_preyOnly`), so along a solution with
positive initial densities, which keeps them positive (`IsSolution.fst_pos`,
`IsSolution.snd_pos`), `V` is nonincreasing and its derivative is at most
`-γ a (S - K)² / (K (a + K))`. Such a solution is bounded (`IsSolution.fst_le_max`,
`IsSolution.snd_le_mul_max`), so `S'` is bounded (`IsSolution.exists_abs_fst_deriv_le`), and
`S → K` by
`MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation` applied to `V` and
`|S - K|`. Then `V` converges to some `L ≥ 0` and `x → y L`. If `L > 0`, then `S'` would tend to
`-m L K / (a + K) < 0` and drive `S` below `0`; so `L = 0`.

Case (ii) uses the Lyapunov function of Ardito and Ricciardi,
`V(S, x) = x^θ ∫_λ^S (p(σ) - D₀) / p(σ) dσ + (1 / y) ∫_{x*}^x η^(θ - 1) (η - x*) dη` with
`p(S) = m S / (a + S)` (Hsu's (3.4), printed for the conversion constant `c = 1`, with the factor
`c = 1 / y` on its second integral), here with `θ = 2 λ γ (a + λ) / (a m K)`. Its first integral is
`a / (a + λ) · g(λ, S)`, and `V` takes the value `V₀ = x*^(θ + 1) / (y θ (θ + 1))` on the prey axis;
the proof works with `θ (θ + 1) y (V - V₀) = x^θ (θ (θ + 1) y a / (a + λ) · g(λ, S) - (θ + 1) x* +
θ x)`, whose derivative along a solution is
`x^θ θ (θ + 1) γ y a / (K (a + λ) (a + S)) · (S - λ) ((S - λ) (K - a - λ - S) + 2 λ g(λ, S))`
(`IsSolution.hasDerivAt_coexistenceLyapunov`). For `K ≤ a + 2λ` the last factor is at most
`-(S - λ)⁴ / (S + λ)` (`sub_mul_coexistence_le`, from the Padé bounds `2 (s - 1) / (s + 1) ≤ log s`
for `s ≥ 1` and `log s ≤ 2 (s - 1) / (s + 1)` for `0 < s ≤ 1`, both from Mathlib's
`Real.le_log_one_add_of_nonneg`), so `V` is nonincreasing. Because `V` is finite on the prey axis,
its decrease alone does not keep the predator away from `0`: every solution with positive initial
densities reaches the region `V < V₀` (`IsSolution.exists_below_axisLevel`). The proof is by
contradiction: while `V ≥ V₀`, `S` can be close to `λ` only while the predator is large, so `S`
falls through a strip around `λ` (`exists_strip`); if `S` stayed above `λ`, the predator would
grow exponentially, against the biomass bound, and if `S` fell below `λ - η`, the predator would
decay exponentially and the prey would then grow, which it cannot. Once `V < V₀`, `x^θ` is bounded
below, and `S → λ` by `MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation`
applied to `V` and `|S - λ|`. Finally `x → x*`: `x'` is bounded, and if `x` stayed at distance `ε`
from `x*` on a time interval of length `δ`, `S` would move by at least a fixed amount on it, as
`S' - (D₀ / y) (x* - x) → 0`. This is a one-sided Barbălat argument written out directly: the
public `MetaMathlibExt.tendsto_zero_of_uniformContinuousOn_Ici_of_integral_tendsto` is in integral
form, and applying it to `S'` would need the uniform continuity of `S'` along the solution,
through a bound on its time derivative computed from the vector field, and the fundamental theorem
of calculus for `S'`, while the direct argument uses only the bound on `x'`.

`preyOnlyLyapunov` is an undocumented part of the proof. Supporting public lemmas:
`IsSolution.hasDerivAt_fst`, `IsSolution.hasDerivAt_snd`, `IsSolution.continuousOn_fst`,
`IsSolution.continuousOn_snd`, `IsSolution.fst_pos`, `IsSolution.snd_pos`,
`IsSolution.fst_le_max`, `IsSolution.eventually_fst_le` (for positive initial densities and
`ε > 0`, eventually `S ≤ K + ε`), `IsSolution.fst_add_snd_div_le` (along every solution, the total
biomass `S + x / y` stays at most `max (S(0) + x(0) / y, K (γ + D₀)² / (4 γ D₀))`),
`IsSolution.snd_le_mul_max` (for `S(0) > 0`, hence `x ≤ y max (S(0) + x(0) / y, K (γ + D₀)² /
(4 γ D₀))`), `abs_fst_field_le` (a bound on `|S'|` at a state), `IsSolution.exists_abs_fst_deriv_le`
(`|S'|` is bounded along a solution with positive initial densities), `div_le_preyOnlyLyapunov`,
`preyOnlyLyapunov_nonneg`, `IsSolution.hasDerivAt_preyOnlyLyapunov`, `rate_le_of_preyOnly`, and
for case (ii) `lam_pos` (`λ > 0` for `m > D₀`), `rate_sub_eq`
(`m S / (a + S) - D₀ = m a (S - λ) / ((a + S) (a + λ))`), `coexistenceEq_snd_pos`, `logistic_lam`
(`γ λ (1 - λ / K) = D₀ x* / y`), `exists_strip`, `IsSolution.exists_below_axisLevel`,
`sub_mul_coexistence_le` and `IsSolution.hasDerivAt_coexistenceLyapunov`.

## References

* K.-S. Cheng, *Uniqueness of a limit cycle for a predator-prey system*, SIAM J. Math. Anal. 12
  (1981) 541–548, §1, <https://doi.org/10.1137/0512047>, which lists cases (i)–(iii) among the
  results of S. B. Hsu, S. P. Hubbell and P. Waltman, *Competing predators*, SIAM J. Appl. Math. 35
  (1978) 617–625, <https://doi.org/10.1137/0135051>, and *A contribution to the theory of competing
  predators*, Ecol. Monogr. 48 (1978) 337–349, <https://doi.org/10.2307/2937235>.
* A. Ardito and P. Ricciardi, *Lyapunov functions for a generalized Gause-type model*, J. Math.
  Biol. 33 (1995) 816–828, <https://doi.org/10.1007/BF00187283>, as presented in S.-B. Hsu, *A
  survey of constructing Lyapunov functions for mathematical models in population biology*,
  Taiwanese J. Math. 9 (2005) 151–173, <https://doi.org/10.11650/twjm/1500407791>, §3, (3.4).
-/

@[expose] public section

open Filter Topology Set

namespace Domains.Biology.Ecology.RosenzweigMacArthur

/-- **Rosenzweig–MacArthur parameters.** Parameters of the Rosenzweig–MacArthur model, all
positive.

Source: K.-S. Cheng, "Uniqueness of a limit cycle for a predator-prey system", SIAM J. Math.
Anal. 12 (1981) 541–548, §1, pp. 541–542. -/
structure Params where
  /-- Prey growth rate. -/
  γ : ℝ
  /-- Prey carrying capacity. -/
  K : ℝ
  /-- Maximal predation rate. -/
  m : ℝ
  /-- Half-saturation constant. -/
  a : ℝ
  /-- Yield: predator biomass produced per unit of prey consumed. -/
  y : ℝ
  /-- Predator death rate. -/
  D₀ : ℝ
  /-- The prey growth rate is positive. -/
  γ_pos : 0 < γ
  /-- The carrying capacity is positive. -/
  K_pos : 0 < K
  /-- The maximal predation rate is positive. -/
  m_pos : 0 < m
  /-- The half-saturation constant is positive. -/
  a_pos : 0 < a
  /-- The yield is positive. -/
  y_pos : 0 < y
  /-- The predator death rate is positive. -/
  D₀_pos : 0 < D₀

namespace Params

variable (p : Params)

/-- **Rosenzweig–MacArthur vector field.** The vector field
`(γ S (1 - S/K) - (m/y) x S/(a + S), x (m S/(a + S) - D₀))` at `(S, x)`, for all real `S` and
`x`, with a quotient by `a + S = 0` read as `0`.

Cheng's version: the right-hand side of system (2), with positive constants `γ, K, m, y, a, D₀`
and initial densities `S(0) > 0` and `x(0) > 0`.

Source: Cheng (1981), §1, pp. 541–542. -/
noncomputable def field (z : ℝ × ℝ) : ℝ × ℝ :=
  (p.γ * z.1 * (1 - z.1 / p.K) - p.m / p.y * z.2 * z.1 / (p.a + z.1),
    z.2 * (p.m * z.1 / (p.a + z.1) - p.D₀))

/-- **Solution of the model.** `z` solves the model on `[0, ∞)`: `z'(t) = field (z t)` for every
`t ≥ 0`, the derivative at `t = 0` being two-sided, from any initial point `z(0)`.

Cheng's version: the solutions of system (2) with `S(0) > 0` and `x(0) > 0`.

Source: Cheng (1981), §1, pp. 541–542. -/
def IsSolution (z : ℝ → ℝ × ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → HasDerivAt z (p.field (z t)) t

/-- **Break-even prey density.** The break-even prey density `λ = a / (m / D₀ - 1)`, for all
parameters, with `a / 0` read as `0` when `m = D₀`.

Cheng's version: `λ = a / (b - 1)` with `b = m / D₀ > 1`.

Source: Cheng (1981), §1, pp. 541–542. -/
noncomputable def lam : ℝ := p.a / (p.m / p.D₀ - 1)

/-- **Coexistence equilibrium.** The point `(λ, x*)` with `x* = (γ y / m) (1 - λ / K) (a + λ)`, for
all parameters.

Cheng's version: the critical point `(λ, x*)` of system (2), with
`x* = (γ y / m) (1 - λ / K) (a + λ)`, in cases (ii) and (iii), where `m > D₀` and `λ < K`.

Source: Cheng (1981), §1, pp. 541–542. -/
noncomputable def coexistenceEq : ℝ × ℝ :=
  (p.lam, p.γ * p.y / p.m * (1 - p.lam / p.K) * (p.a + p.lam))

-- The Lyapunov function of the predator-free equilibrium `(K, 0)`, used at positive prey
-- densities `S`: `V(S, x) = a / (a + K) · g(K, S) + x / y`, with the Volterra function
-- `g(K, S) = S - K - K log (S / K)` of `SEIRVital.volterra`.
noncomputable def preyOnlyLyapunov (w : ℝ × ℝ) : ℝ :=
  p.a / (p.a + p.K) * MathlibExt.Biology.Epidemiology.SEIRVital.volterra p.K w.1 + w.2 / p.y

/-! ### Solutions: derivatives, positivity and bounds -/

section Solution

variable {p} {z : ℝ → ℝ × ℝ}

-- Along a solution, the prey and predator densities have the derivatives given by the two
-- components of the field at every `t ≥ 0`.
theorem IsSolution.hasDerivAt_fst (hz : p.IsSolution z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (z s).1)
      (p.γ * (z t).1 * (1 - (z t).1 / p.K) - p.m / p.y * (z t).2 * (z t).1 / (p.a + (z t).1))
      t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t (hz t ht)

theorem IsSolution.hasDerivAt_snd (hz : p.IsSolution z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (z s).2) ((z t).2 * (p.m * (z t).1 / (p.a + (z t).1) - p.D₀)) t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t (hz t ht)

theorem IsSolution.continuousOn_fst (hz : p.IsSolution z) :
    ContinuousOn (fun s => (z s).1) (Ici 0) :=
  fun _ hs => (hz.hasDerivAt_fst hs).continuousAt.continuousWithinAt

theorem IsSolution.continuousOn_snd (hz : p.IsSolution z) :
    ContinuousOn (fun s => (z s).2) (Ici 0) :=
  fun _ hs => (hz.hasDerivAt_snd hs).continuousAt.continuousWithinAt

-- A solution that starts with a positive prey density keeps it positive on `[0, ∞)`: up to the
-- first time `τ` at which it would vanish, the prey density solves the linear equation
-- `S' = g S` with a continuous coefficient `g`, so it vanishes on all of `[0, τ]`.
theorem IsSolution.fst_pos (hz : p.IsSolution z) (h₀ : 0 < (z 0).1) {t : ℝ} (ht : 0 ≤ t) :
    0 < (z t).1 := by
  have hc := hz.continuousOn_fst
  by_contra hneg
  push Not at hneg
  set Z : Set ℝ := Icc 0 t ∩ (fun s => (z s).1) ⁻¹' Iic 0 with hZ
  have hZc : IsCompact Z := isCompact_Icc.of_isClosed_subset
    ((hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    inter_subset_left
  have hτZ : sInf Z ∈ Z := hZc.sInf_mem ⟨t, ⟨ht, le_rfl⟩, hneg⟩
  set τ := sInf Z with hτ
  have hbefore : ∀ s ∈ Ico 0 τ, 0 < (z s).1 := by
    intro s hs
    by_contra hns
    push Not at hns
    exact absurd (csInf_le hZc.bddBelow ⟨⟨hs.1, hs.2.le.trans hτZ.1.2⟩, hns⟩) (not_le.mpr hs.2)
  have hτpos : 0 < τ := by
    rcases hτZ.1.1.eq_or_lt with h | h
    · exact absurd (h ▸ hτZ.2 : (z 0).1 ≤ 0) (not_le.mpr h₀)
    · exact h
  have hτ0 : (z τ).1 = 0 := by
    refine le_antisymm hτZ.2 (ge_of_tendsto
      (((hz.hasDerivAt_fst hτZ.1.1).continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio τ))) ?_)
    filter_upwards [Ioo_mem_nhdsLT hτpos] with s hs
    exact (hbefore s ⟨hs.1.le, hs.2⟩).le
  have hnn : ∀ s ∈ Icc 0 τ, 0 ≤ (z s).1 := fun s hs => by
    rcases hs.2.lt_or_eq with h | h
    · exact (hbefore s ⟨hs.1, h⟩).le
    · rw [h, hτ0]
  have hzero := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul (I := Icc 0 τ) isPreconnected_Icc
    (d := fun s => (z s).1)
    (g := fun s => p.γ * (1 - (z s).1 / p.K) - p.m / p.y * (z s).2 / (p.a + (z s).1))
    ?_ ?_ ⟨hτpos.le, le_rfl⟩ hτ0 0 ⟨le_rfl, hτpos.le⟩
  · exact h₀.ne' hzero
  · have hsub : Icc (0 : ℝ) τ ⊆ Ici 0 := Icc_subset_Ici_self
    have hS := hc.mono hsub
    have hx := hz.continuousOn_snd.mono hsub
    exact (continuousOn_const.mul (continuousOn_const.sub (hS.div_const _))).sub
      ((continuousOn_const.mul hx).div (continuousOn_const.add hS)
        fun s hs => (add_pos_of_pos_of_nonneg p.a_pos (hnn s hs)).ne')
  · intro s hs
    convert hz.hasDerivAt_fst hs.1 using 1
    ring

-- A solution that starts with positive densities keeps a positive predator density on `[0, ∞)`.
theorem IsSolution.snd_pos (hz : p.IsSolution z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2)
    {t : ℝ} (ht : 0 ≤ t) : 0 < (z t).2 := by
  refine MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul
    (d := fun s => (z s).2) (g := fun s => p.m * (z s).1 / (p.a + (z s).1) - p.D₀) ?_ ?_ h₀₂ ht
  · exact ((continuousOn_const.mul hz.continuousOn_fst).div
      (continuousOn_const.add hz.continuousOn_fst)
        fun s hs => (add_pos p.a_pos (hz.fst_pos h₀₁ hs)).ne').sub continuousOn_const
  · intro s hs
    convert (hz.hasDerivAt_snd hs).hasDerivWithinAt using 1
    ring

-- Along a solution with positive initial densities, the prey density never exceeds the larger
-- of its initial value and the carrying capacity.
theorem IsSolution.fst_le_max (hz : p.IsSolution z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2)
    {t : ℝ} (ht : 0 ≤ t) : (z t).1 ≤ max (z 0).1 p.K :=
  MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := 0)
    (fun s hs => hz.hasDerivAt_fst hs) (le_max_left _ _) (fun s hs h1 _ => by
      have hS := hz.fst_pos h₀₁ hs
      have hx := hz.snd_pos h₀₁ h₀₂ hs
      have hK : p.K < (z s).1 := (le_max_right _ _).trans_lt h1
      have hlog : p.γ * (z s).1 * (1 - (z s).1 / p.K) ≤ 0 := by
        have : 1 - (z s).1 / p.K < 0 := by rw [sub_neg, one_lt_div p.K_pos]; exact hK
        have := mul_pos p.γ_pos hS
        nlinarith
      have hpred : 0 ≤ p.m / p.y * (z s).2 * (z s).1 / (p.a + (z s).1) := by
        have := p.m_pos; have := p.y_pos; have := p.a_pos
        positivity
      rw [zero_mul]
      linarith) t ht

-- Along a solution with positive initial densities, the prey density is eventually at most
-- `K + ε`, for every `ε > 0`.
theorem IsSolution.eventually_fst_le (hz : p.IsSolution z) (h₀₁ : 0 < (z 0).1)
    (h₀₂ : 0 < (z 0).2) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, (z t).1 ≤ p.K + ε := by
  have hK := p.K_pos
  have hγ := p.γ_pos
  refine MathlibExt.Analysis.ODE.BarrierDissipation.eventually_le_of_deriv_le (t₀ := 0)
    (c := p.γ * (p.K + ε) * ε / p.K) (by positivity) (fun t ht => hz.hasDerivAt_fst ht.le)
    fun t ht hle => ?_
  have hS := hz.fst_pos h₀₁ ht.le
  have hx := hz.snd_pos h₀₁ h₀₂ ht.le
  have hpred : 0 ≤ p.m / p.y * (z t).2 * (z t).1 / (p.a + (z t).1) := by
    have := p.m_pos; have := p.y_pos; have := p.a_pos
    positivity
  have hlog : p.γ * (z t).1 * (1 - (z t).1 / p.K) ≤ -(p.γ * (p.K + ε) * ε / p.K) := by
    have heq : p.γ * (z t).1 * (1 - (z t).1 / p.K) =
        -(p.γ * ((z t).1 * ((z t).1 - p.K)) / p.K) := by
      field_simp
      ring
    rw [heq, neg_le_neg_iff]
    refine div_le_div_of_nonneg_right ?_ hK.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hle (by linarith) hε.le hS.le) hγ.le
  linarith

-- Along every solution, the total biomass `S + x / y` never exceeds the larger of its initial
-- value and `K (γ + D₀)² / (4 γ D₀)`: its derivative is `γ S (1 - S / K) - (D₀ / y) x`, which is
-- at most `D₀ (K (γ + D₀)² / (4 γ D₀) - (S + x / y))`.
theorem IsSolution.fst_add_snd_div_le (hz : p.IsSolution z) {t : ℝ} (ht : 0 ≤ t) :
    (z t).1 + (z t).2 / p.y ≤
      max ((z 0).1 + (z 0).2 / p.y) (p.K * (p.γ + p.D₀) ^ 2 / (4 * p.γ * p.D₀)) := by
  have hK := p.K_pos
  have hγ := p.γ_pos
  have hD := p.D₀_pos
  have hy := p.y_pos
  refine MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := -p.D₀)
    (f := fun s => (z s).1 + (z s).2 / p.y)
    (fun s hs => (hz.hasDerivAt_fst hs).add ((hz.hasDerivAt_snd hs).div_const p.y))
    (le_max_left _ _) (fun s _ _ _ => ?_) t ht
  have hc : p.K * (p.γ + p.D₀) ^ 2 / (4 * p.γ * p.D₀) ≤
      max ((z 0).1 + (z 0).2 / p.y) (p.K * (p.γ + p.D₀) ^ 2 / (4 * p.γ * p.D₀)) :=
    le_max_right _ _
  -- the quadratic `γ S (1 - S / K) + D₀ S` is at most `K (γ + D₀)² / (4 γ)`
  have hq : p.γ * (z s).1 * (1 - (z s).1 / p.K) + p.D₀ * (z s).1 ≤
      p.D₀ * (p.K * (p.γ + p.D₀) ^ 2 / (4 * p.γ * p.D₀)) := by
    have heq : p.D₀ * (p.K * (p.γ + p.D₀) ^ 2 / (4 * p.γ * p.D₀)) -
        (p.γ * (z s).1 * (1 - (z s).1 / p.K) + p.D₀ * (z s).1) =
        p.γ / p.K * ((z s).1 - p.K * (p.γ + p.D₀) / (2 * p.γ)) ^ 2 := by
      field_simp
      ring
    have : 0 ≤ p.γ / p.K * ((z s).1 - p.K * (p.γ + p.D₀) / (2 * p.γ)) ^ 2 := by positivity
    linarith
  have hderiv : p.γ * (z s).1 * (1 - (z s).1 / p.K) -
      p.m / p.y * (z s).2 * (z s).1 / (p.a + (z s).1) +
      (z s).2 * (p.m * (z s).1 / (p.a + (z s).1) - p.D₀) / p.y =
      p.γ * (z s).1 * (1 - (z s).1 / p.K) + p.D₀ * (z s).1 -
        p.D₀ * ((z s).1 + (z s).2 / p.y) := by
    field_simp
    ring
  rw [hderiv]
  nlinarith

-- Along a solution with a positive initial prey density, the predator density never exceeds
-- `y max (S(0) + x(0) / y, K (γ + D₀)² / (4 γ D₀))`.
theorem IsSolution.snd_le_mul_max (hz : p.IsSolution z) (h₀₁ : 0 < (z 0).1) {t : ℝ}
    (ht : 0 ≤ t) : (z t).2 ≤
      p.y * max ((z 0).1 + (z 0).2 / p.y) (p.K * (p.γ + p.D₀) ^ 2 / (4 * p.γ * p.D₀)) := by
  have h1 := hz.fst_add_snd_div_le ht
  have h2 : (z t).2 / p.y ≤
      max ((z 0).1 + (z 0).2 / p.y) (p.K * (p.γ + p.D₀) ^ 2 / (4 * p.γ * p.D₀)) := by
    linarith [hz.fst_pos h₀₁ ht]
  rwa [div_le_iff₀ p.y_pos, mul_comm] at h2

end Solution

-- At a state with `0 < S ≤ B`, `0 ≤ x ≤ X` and `K ≤ B`, the prey's rate of change is at most
-- `γ B (1 + B / K) + (m / y) X` in absolute value.
theorem abs_fst_field_le {S x B X : ℝ} (hS : 0 < S) (hSB : S ≤ B) (hKB : p.K ≤ B) (hx : 0 ≤ x)
    (hxX : x ≤ X) :
    |p.γ * S * (1 - S / p.K) - p.m / p.y * x * S / (p.a + S)| ≤
      p.γ * B * (1 + B / p.K) + p.m / p.y * X := by
  have hK := p.K_pos
  have hγ := p.γ_pos
  have hm := p.m_pos
  have hy := p.y_pos
  have ha := p.a_pos
  have hBpos : 0 < B := hK.trans_le hKB
  have hfrac : S / (p.a + S) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hpred0 : 0 ≤ p.m / p.y * x * S / (p.a + S) := by positivity
  have hpred : p.m / p.y * x * S / (p.a + S) ≤ p.m / p.y * X := by
    rw [mul_div_assoc]
    calc p.m / p.y * x * (S / (p.a + S)) ≤ p.m / p.y * x * 1 :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ ≤ p.m / p.y * X := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hxX (by positivity)
  have hlog1 : p.γ * S * (1 - S / p.K) ≤ p.γ * B * (1 + B / p.K) := by
    have h1 : 1 - S / p.K ≤ 1 + B / p.K := by
      have := div_pos hS hK; have := div_pos hBpos hK; linarith
    calc p.γ * S * (1 - S / p.K) ≤ p.γ * S * (1 + B / p.K) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ p.γ * B * (1 + B / p.K) := by
          have := div_pos hBpos hK
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSB hγ.le) (by positivity)
  have hlog2 : -(p.γ * B * (1 + B / p.K)) ≤ p.γ * S * (1 - S / p.K) := by
    have heq : p.γ * S * (1 - S / p.K) = p.γ * S - p.γ * (S * S) / p.K := by ring
    have heqB : p.γ * B * (1 + B / p.K) = p.γ * B + p.γ * (B * B) / p.K := by ring
    rw [heq, heqB]
    have h1 : p.γ * (S * S) / p.K ≤ p.γ * (B * B) / p.K :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul hSB hSB hS.le hBpos.le) hγ.le) hK.le
    have h2 : 0 ≤ p.γ * S := by positivity
    have h3 : 0 ≤ p.γ * B := by positivity
    linarith
  rw [abs_le]
  constructor <;> linarith

section Solution

variable {p} {z : ℝ → ℝ × ℝ}

-- Along a solution with positive initial densities, the prey's rate of change is bounded on
-- `[0, ∞)`.
theorem IsSolution.exists_abs_fst_deriv_le (hz : p.IsSolution z) (h₀₁ : 0 < (z 0).1)
    (h₀₂ : 0 < (z 0).2) : ∃ M, 0 ≤ M ∧ ∀ t, 0 ≤ t →
      |p.γ * (z t).1 * (1 - (z t).1 / p.K) - p.m / p.y * (z t).2 * (z t).1 / (p.a + (z t).1)| ≤
        M := by
  have h := fun t (ht : 0 ≤ t) => p.abs_fst_field_le (hz.fst_pos h₀₁ ht)
    (hz.fst_le_max h₀₁ h₀₂ ht) (le_max_right _ _) (hz.snd_pos h₀₁ h₀₂ ht).le
    (hz.snd_le_mul_max h₀₁ ht)
  exact ⟨_, (abs_nonneg _).trans (h 0 le_rfl), h⟩

end Solution

/-! ### The Lyapunov function of the predator-free equilibrium -/

section Lyapunov

-- For `S > 0`, `x / y ≤ V(S, x)`; if also `x ≥ 0`, then `V(S, x) ≥ 0`.
theorem div_le_preyOnlyLyapunov {w : ℝ × ℝ} (h1 : 0 < w.1) : w.2 / p.y ≤ p.preyOnlyLyapunov w := by
  have := mul_nonneg (div_pos p.a_pos (add_pos p.a_pos p.K_pos)).le
    (MathlibExt.Biology.Epidemiology.SEIRVital.volterra_nonneg p.K_pos h1)
  unfold preyOnlyLyapunov
  linarith

theorem preyOnlyLyapunov_nonneg {w : ℝ × ℝ} (h1 : 0 < w.1) (h2 : 0 ≤ w.2) :
    0 ≤ p.preyOnlyLyapunov w :=
  (div_nonneg h2 p.y_pos.le).trans (p.div_le_preyOnlyLyapunov h1)

variable {p} {z : ℝ → ℝ × ℝ}

-- Along a solution at a time with a positive prey density, `V` has the derivative
-- `-γ a (S - K)² / (K (a + K)) + (x / y) (m K / (a + K) - D₀)`.
theorem IsSolution.hasDerivAt_preyOnlyLyapunov (hz : p.IsSolution z) {t : ℝ} (ht : 0 ≤ t)
    (hS : 0 < (z t).1) :
    HasDerivAt (fun s => p.preyOnlyLyapunov (z s))
      (-(p.γ * p.a / (p.K * (p.a + p.K))) * ((z t).1 - p.K) ^ 2 +
        (z t).2 / p.y * (p.m * p.K / (p.a + p.K) - p.D₀)) t := by
  have hK := p.K_pos
  have ha := p.a_pos
  have hy := p.y_pos
  have haS : p.a + (z t).1 ≠ 0 := (add_pos ha hS).ne'
  have haK : p.a + p.K ≠ 0 := (add_pos ha hK).ne'
  have h1 := hz.hasDerivAt_fst ht
  have h2 := hz.hasDerivAt_snd ht
  have hg := (MathlibExt.Biology.Epidemiology.SEIRVital.hasDerivAt_volterra hK.ne'
    hS.ne').comp t h1
  have := (hg.const_mul (p.a / (p.a + p.K))).add (h2.div_const p.y)
  convert this using 1
  · funext s
    simp only [preyOnlyLyapunov, Pi.add_apply, Function.comp_apply]
  · field_simp
    ring

end Lyapunov

/-! ### Case (i): predator extinction -/

-- Under the hypothesis of case (i), the predator's per-capita growth rate at the carrying
-- capacity is not positive: `m K / (a + K) ≤ D₀`.
theorem rate_le_of_preyOnly (h : p.m ≤ p.D₀ ∨ (p.D₀ < p.m ∧ p.K ≤ p.lam)) :
    p.m * p.K / (p.a + p.K) ≤ p.D₀ := by
  have hK := p.K_pos
  have ha := p.a_pos
  have hm := p.m_pos
  have hD := p.D₀_pos
  rw [div_le_iff₀ (by positivity)]
  rcases h with h | ⟨h1, h2⟩
  · nlinarith
  · have hpos : 0 < p.m / p.D₀ - 1 := by rw [sub_pos, one_lt_div hD]; exact h1
    have h3 := (le_div_iff₀ hpos).1 h2
    have h4 : p.K * (p.m / p.D₀ - 1) * p.D₀ = p.K * p.m - p.K * p.D₀ := by
      field_simp
    nlinarith

/-- **Case (i): predator extinction.** For positive parameters with `m ≤ D₀`, or `m > D₀` and
`K ≤ λ`, every solution on `[0, ∞)` with `S(0) > 0` and `x(0) > 0` converges to
`(K, 0)`.

Source: case (i) as listed by K.-S. Cheng, "Uniqueness of a limit cycle for a predator-prey
system", SIAM J. Math. Anal. 12 (1981) 541–548, §1, among the results of S. B. Hsu, S. P. Hubbell
and P. Waltman, "Competing predators", SIAM J. Appl. Math. 35 (1978) 617–625, and "A contribution
to the theory of competing predators", Ecol. Monogr. 48 (1978) 337–349. The proof, through the
function
`V(S, x) = a / (a + K) · (S - K - K log (S / K)) + x / y`, which is nonincreasing along such
solutions, is derived here. -/
theorem tendsto_preyOnly (h : p.m ≤ p.D₀ ∨ (p.D₀ < p.m ∧ p.K ≤ p.lam))
    (z : ℝ → ℝ × ℝ) (hz : p.IsSolution z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    Tendsto z atTop (𝓝 (p.K, 0)) := by
  open MathlibExt.Analysis.ODE.BarrierDissipation in
  have hK := p.K_pos
  have ha := p.a_pos
  have hy := p.y_pos
  have hγ := p.γ_pos
  have hm := p.m_pos
  have hS : ∀ t, 0 ≤ t → 0 < (z t).1 := fun t ht => hz.fst_pos h₀₁ ht
  have hx : ∀ t, 0 ≤ t → 0 < (z t).2 := fun t ht => hz.snd_pos h₀₁ h₀₂ ht
  have hrate := p.rate_le_of_preyOnly h
  set κ := p.γ * p.a / (p.K * (p.a + p.K)) with hκ
  have hκpos : 0 < κ := by positivity
  -- `W = V ∘ z` is nonincreasing, with derivative at most `-κ (S - K)²`
  set W : ℝ → ℝ := fun t => p.preyOnlyLyapunov (z t) with hW
  set W' : ℝ → ℝ := fun t => -κ * ((z t).1 - p.K) ^ 2 +
    (z t).2 / p.y * (p.m * p.K / (p.a + p.K) - p.D₀) with hW'
  have hWw : ∀ t, 0 ≤ t → HasDerivWithinAt W (W' t) (Ici 0) t := fun t ht =>
    (hz.hasDerivAt_preyOnlyLyapunov ht (hS t ht)).hasDerivWithinAt
  have hWle : ∀ t, 0 ≤ t → W' t ≤ -κ * ((z t).1 - p.K) ^ 2 := fun t ht => by
    have : (z t).2 / p.y * (p.m * p.K / (p.a + p.K) - p.D₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hx t ht).le hy.le) (by linarith)
    simp only [hW']
    linarith
  have hW0 : ∀ t, 0 ≤ t → 0 ≤ W t := fun t ht =>
    p.preyOnlyLyapunov_nonneg (hS t ht) (hx t ht).le
  have hanti : AntitoneOn W (Ici 0) := by
    intro s hs t _ hst
    have := le_sub_of_deriv_le (c := 0) hs hst hWw fun τ hτ => by
      have := hWle τ (hs.trans hτ.1)
      have := mul_nonneg hκpos.le (sq_nonneg ((z τ).1 - p.K))
      linarith
    linarith
  -- `|S'| ≤ M`
  obtain ⟨M, -, hSM'⟩ := hz.exists_abs_fst_deriv_le h₀₁ h₀₂
  set S' : ℝ → ℝ := fun t => p.γ * (z t).1 * (1 - (z t).1 / p.K) -
    p.m / p.y * (z t).2 * (z t).1 / (p.a + (z t).1) with hS'
  have hSw : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => (z s).1) (S' t) (Ici 0) t := fun t ht =>
    (hz.hasDerivAt_fst ht).hasDerivWithinAt
  have hSM : ∀ t, 0 ≤ t → |S' t| ≤ M := hSM'
  -- the prey density tends to `K`
  have hSK : Tendsto (fun t => (z t).1) atTop (𝓝 p.K) := by
    have hg := tendsto_zero_of_dissipation (W := W) (g := fun t => |(z t).1 - p.K|) (t₀ := 0)
      (M := M) (m := 0) hanti hW0 (fun _ _ => abs_nonneg _) (fun s t hs hst => ?_)
      (fun ε hε => ?_)
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Real.norm_eq_abs] using hg
    · have h1 := abs_sub_abs_le_abs_sub ((z t).1 - p.K) ((z s).1 - p.K)
      have h2 := norm_sub_le_of_deriv (f := fun s => (z s).1) (f' := S') hSw
        (fun τ hτ => by rw [Real.norm_eq_abs]; exact hSM τ hτ) hs hst
      rw [Real.norm_eq_abs] at h2
      have h3 : (z t).1 - p.K - ((z s).1 - p.K) = (z t).1 - (z s).1 := by ring
      rw [h3] at h1
      linarith
    · refine ⟨κ * ε ^ 2, by positivity, fun s t hs hst hgε => ?_⟩
      exact le_sub_of_deriv_le hs hst hWw fun τ hτ => by
        have h1 := hWle τ (hs.trans hτ.1)
        have h2 : ε ^ 2 ≤ ((z τ).1 - p.K) ^ 2 := by
          rw [← sq_abs ((z τ).1 - p.K)]
          exact pow_le_pow_left₀ hε.le (hgε τ hτ) 2
        nlinarith
  -- `W` converges, to some `L ≥ 0`
  obtain ⟨L, hWL⟩ : ∃ L, Tendsto W atTop (𝓝 L) := by
    set W₁ : ℝ → ℝ := fun t => W (max t 0) with hW₁
    have hanti₁ : Antitone W₁ := fun s t hst =>
      hanti (le_max_right s 0) (le_max_right t 0) (max_le_max hst le_rfl)
    have hbdd : BddBelow (Set.range W₁) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact hW0 _ (le_max_right t 0)⟩
    refine ⟨⨅ t, W₁ t, (tendsto_atTop_ciInf hanti₁ hbdd).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [hW₁, max_eq_left ht]
  have hL0 : 0 ≤ L := ge_of_tendsto hWL (eventually_atTop.2 ⟨0, fun t ht => hW0 t ht⟩)
  -- the predator density tends to `y L`
  have hlogK : Tendsto (fun t => MathlibExt.Biology.Epidemiology.SEIRVital.volterra p.K (z t).1)
      atTop (𝓝 0) := by
    have := ((MathlibExt.Biology.Epidemiology.SEIRVital.hasDerivAt_volterra hK.ne'
      hK.ne').continuousAt.tendsto).comp hSK
    simpa [Function.comp_def, MathlibExt.Biology.Epidemiology.SEIRVital.volterra,
      div_self hK.ne'] using this
  have hxL : Tendsto (fun t => (z t).2) atTop (𝓝 (p.y * L)) := by
    have := (hWL.sub (hlogK.const_mul (p.a / (p.a + p.K)))).const_mul p.y
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [hW, preyOnlyLyapunov]
    field_simp
    ring
  -- `L = 0`: otherwise the prey's derivative would tend to a negative limit
  have hL : L = 0 := by
    by_contra hL0'
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL0')
    have hS'lim : Tendsto S' atTop (𝓝 (-(p.m * L * p.K / (p.a + p.K)))) := by
      have h1 := (hSK.const_mul p.γ).mul ((hSK.div_const p.K).const_sub 1)
      have h2 := ((hxL.const_mul (p.m / p.y)).mul hSK).div (hSK.const_add p.a)
        (add_pos ha hK).ne'
      convert h1.sub h2 using 2
      field_simp
      ring
    set c := p.m * L * p.K / (2 * (p.a + p.K)) with hc
    have hcpos : 0 < c := by positivity
    have hlt : -(p.m * L * p.K / (p.a + p.K)) < -c := by
      rw [neg_lt_neg_iff, hc]
      have : 0 < p.m * L * p.K / (p.a + p.K) := by positivity
      linarith [show p.m * L * p.K / (2 * (p.a + p.K)) = p.m * L * p.K / (p.a + p.K) / 2 by
        field_simp]
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((hS'lim.eventually (gt_mem_nhds hlt)).and (eventually_ge_atTop 0))
    have hT0 : 0 ≤ T := (hT T le_rfl).2
    have hT1 : T ≤ T + (z T).1 / c + 1 := by
      have := div_pos (hS T hT0) hcpos
      linarith
    have hdrop := le_sub_of_deriv_le (f := fun s => (z s).1) (w := S') (c := c) hT0 hT1 hSw
      fun τ hτ => (hT τ hτ.1).1.le
    have hpos := hS (T + (z T).1 / c + 1) (hT0.trans hT1)
    have heq : c * (T + (z T).1 / c + 1 - T) = (z T).1 + c := by
      field_simp
      ring
    linarith
  have hx0 : Tendsto (fun t => (z t).2) atTop (𝓝 0) := by
    simpa [hL] using hxL
  exact hSK.prodMk_nhds hx0

/-! ### Case (ii): the coexistence point and persistence of the predator -/

section Coexistence

open MathlibExt.Biology.Epidemiology.SEIRVital (volterra volterra_nonneg hasDerivAt_volterra)

-- With `m > D₀`, the break-even density is positive.
theorem lam_pos (hm : p.D₀ < p.m) : 0 < p.lam := by
  have hD := p.D₀_pos
  unfold lam
  exact div_pos p.a_pos (by rw [sub_pos, one_lt_div hD]; exact hm)

-- With `m > D₀`, the predator's per-capita growth rate at prey density `S > -a` is
-- `m S / (a + S) - D₀ = m a (S - λ) / ((a + S) (a + λ))`.
theorem rate_sub_eq (hm : p.D₀ < p.m) {S : ℝ} (hS : 0 < p.a + S) :
    p.m * S / (p.a + S) - p.D₀ = p.m * p.a * (S - p.lam) / ((p.a + S) * (p.a + p.lam)) := by
  have hD := p.D₀_pos
  have ha := p.a_pos
  have hmD : p.m - p.D₀ ≠ 0 := (sub_pos.2 hm).ne'
  have hl0 := p.lam_pos hm
  have hlam : p.lam = p.a * p.D₀ / (p.m - p.D₀) := by
    unfold lam
    rw [div_sub_one hD.ne']
    field_simp
  rw [hlam]
  field_simp
  ring

-- With `m > D₀` and `λ < K`, the predator density `x*` of the coexistence point is positive.
theorem coexistenceEq_snd_pos (hm : p.D₀ < p.m) (h₁ : p.lam < p.K) : 0 < p.coexistenceEq.2 := by
  have := p.lam_pos hm
  have h : 0 < 1 - p.lam / p.K := by rw [sub_pos, div_lt_one p.K_pos]; exact h₁
  have := p.γ_pos; have := p.y_pos; have := p.m_pos; have := p.a_pos
  simp only [coexistenceEq]
  exact mul_pos (mul_pos (by positivity) h) (by positivity)

-- At the coexistence point the prey's growth balances predation: `γ λ (1 - λ / K) = D₀ x* / y`.
theorem logistic_lam (hm : p.D₀ < p.m) :
    p.γ * p.lam * (1 - p.lam / p.K) = p.D₀ * p.coexistenceEq.2 / p.y := by
  have hD : p.D₀ = p.m * p.lam / (p.a + p.lam) := by
    have := p.rate_sub_eq hm (S := p.lam) (add_pos p.a_pos (p.lam_pos hm))
    rw [sub_self, mul_zero, zero_div, sub_eq_zero] at this
    exact this.symm
  have := p.m_pos; have := p.y_pos; have := (add_pos p.a_pos (p.lam_pos hm)).ne'
  rw [hD]
  simp only [coexistenceEq]
  field_simp

-- Near `λ`, at or above the level `V = V₀` of the Lyapunov function of case (ii): for `θ > 0`
-- there are `η ∈ (0, λ)` and `κ > 0` such that at every state `(S, x)` with `|S - λ| ≤ η`,
-- `x ≥ 0` and `a / (a + λ) · g(λ, S) - x* / (y θ) + x / (y (θ + 1)) ≥ 0`, the prey's rate of
-- change is at most `-κ`.
theorem exists_strip (hm : p.D₀ < p.m) (h₁ : p.lam < p.K) {θ : ℝ} (hθ : 0 < θ) :
    ∃ η > 0, η < p.lam ∧ ∃ κ > 0, ∀ S x : ℝ, |S - p.lam| ≤ η → 0 ≤ x →
      0 ≤ p.a / (p.a + p.lam) * volterra p.lam S - p.coexistenceEq.2 / (p.y * θ) +
        x / (p.y * (θ + 1)) →
      p.γ * S * (1 - S / p.K) - p.m / p.y * x * S / (p.a + S) ≤ -κ := by
  have hl0 := p.lam_pos hm
  have ha := p.a_pos
  have hy := p.y_pos
  have hm0 := p.m_pos
  have hD := p.D₀_pos
  have hx := p.coexistenceEq_snd_pos hm h₁
  set xs := p.coexistenceEq.2 with hxs
  set Φ : ℝ → ℝ := fun S => p.γ * S * (1 - S / p.K) - p.m / p.y * (S / (p.a + S)) *
    ((θ + 1) * (xs / θ - p.y * (p.a / (p.a + p.lam) * volterra p.lam S))) with hΦ
  set κ := p.D₀ * xs / (2 * p.y * θ) with hκ
  have hκpos : 0 < κ := by positivity
  have hΦl : Φ p.lam = -(2 * κ) := by
    have hv : volterra p.lam p.lam = 0 := by
      simp [volterra, div_self hl0.ne']
    have hD' : p.m * p.lam / (p.a + p.lam) = p.D₀ := by
      have := p.rate_sub_eq hm (S := p.lam) (by positivity)
      rwa [sub_self, mul_zero, zero_div, sub_eq_zero] at this
    have hlog := p.logistic_lam hm
    simp only [hΦ, hv, mul_zero, sub_zero, hκ]
    rw [hlog, ← hxs]
    have : p.m / p.y * (p.lam / (p.a + p.lam)) = p.D₀ / p.y := by
      rw [← hD']; field_simp
    rw [this]
    field_simp
    ring
  have hcont : ContinuousAt Φ p.lam := by
    have hvc : ContinuousAt (volterra p.lam) p.lam :=
      (hasDerivAt_volterra hl0.ne' hl0.ne').continuousAt
    exact ((continuousAt_const.mul continuousAt_id).mul (continuousAt_const.sub
      (continuousAt_id.div_const _))).sub ((continuousAt_const.mul (continuousAt_id.div
      (continuousAt_const.add continuousAt_id) (add_pos ha hl0).ne')).mul (continuousAt_const.mul
      (continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.mul hvc)))))
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.continuousAt_iff.1 hcont κ hκpos
  refine ⟨min (δ / 2) (p.lam / 2), by positivity, by
    have := min_le_right (δ / 2) (p.lam / 2); linarith, κ, hκpos, fun S x hS hx0 hG => ?_⟩
  have hSδ : dist S p.lam < δ := by
    rw [Real.dist_eq]; have := min_le_left (δ / 2) (p.lam / 2); linarith
  have hSpos : 0 < S := by
    have := (abs_le.1 hS).1; have := min_le_right (δ / 2) (p.lam / 2); linarith
  have hΦS : Φ S < -κ := by
    have := hδΦ hSδ
    rw [Real.dist_eq, hΦl] at this
    have := (abs_lt.1 this).2
    linarith
  -- `x ≥ (θ + 1) (x* / θ - y A(S))`
  have hxlow : (θ + 1) * (xs / θ - p.y * (p.a / (p.a + p.lam) * volterra p.lam S)) ≤ x := by
    have h1 : xs / (p.y * θ) - p.a / (p.a + p.lam) * volterra p.lam S ≤ x / (p.y * (θ + 1)) := by
      linarith
    have h2 : (θ + 1) * (xs / θ - p.y * (p.a / (p.a + p.lam) * volterra p.lam S)) =
        p.y * (θ + 1) * (xs / (p.y * θ) - p.a / (p.a + p.lam) * volterra p.lam S) := by
      field_simp
    have h3 : x = p.y * (θ + 1) * (x / (p.y * (θ + 1))) := by field_simp
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hcoef : 0 ≤ p.m / p.y * (S / (p.a + S)) := by positivity
  have hpred : p.m / p.y * (S / (p.a + S)) *
      ((θ + 1) * (xs / θ - p.y * (p.a / (p.a + p.lam) * volterra p.lam S))) ≤
      p.m / p.y * x * S / (p.a + S) := by
    calc _ ≤ p.m / p.y * (S / (p.a + S)) * x := mul_le_mul_of_nonneg_left hxlow hcoef
      _ = p.m / p.y * x * S / (p.a + S) := by ring
  have : Φ S = p.γ * S * (1 - S / p.K) - p.m / p.y * (S / (p.a + S)) *
      ((θ + 1) * (xs / θ - p.y * (p.a / (p.a + p.lam) * volterra p.lam S))) := rfl
  linarith

variable {p} {z : ℝ → ℝ × ℝ}

-- **Persistence of the predator.** Let `m > D₀`, `λ < K` and `θ > 0`. Along every solution with
-- positive initial densities, some time `t ≥ 0` has
-- `a / (a + λ) · g(λ, S(t)) - x* / (y θ) + x(t) / (y (θ + 1)) < 0`: the solution reaches the
-- region where the Lyapunov function of case (ii) is below its value on the prey axis.
theorem IsSolution.exists_below_axisLevel (hm : p.D₀ < p.m) (h₁ : p.lam < p.K) {θ : ℝ}
    (hθ : 0 < θ) (hz : p.IsSolution z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    ∃ t, 0 ≤ t ∧ p.a / (p.a + p.lam) * volterra p.lam (z t).1 -
      p.coexistenceEq.2 / (p.y * θ) + (z t).2 / (p.y * (θ + 1)) < 0 := by
  open MathlibExt.Analysis.ODE.BarrierDissipation in
  by_contra hcon
  push Not at hcon
  have hl0 := p.lam_pos hm
  have ha := p.a_pos
  have hm0 := p.m_pos
  have hy := p.y_pos
  have hγ := p.γ_pos
  have hK := p.K_pos
  have hD := p.D₀_pos
  obtain ⟨η, hη, hηl, κ, hκ, hstrip⟩ := p.exists_strip hm h₁ hθ
  have hS : ∀ t, 0 ≤ t → 0 < (z t).1 := fun t ht => hz.fst_pos h₀₁ ht
  have hx : ∀ t, 0 ≤ t → 0 < (z t).2 := fun t ht => hz.snd_pos h₀₁ h₀₂ ht
  -- bounds: `x ≤ y C` and `|S'| ≤ M`
  set C := max ((z 0).1 + (z 0).2 / p.y) (p.K * (p.γ + p.D₀) ^ 2 / (4 * p.γ * p.D₀)) with hC
  have hxX : ∀ t, 0 ≤ t → (z t).2 ≤ p.y * C := fun t ht => hz.snd_le_mul_max h₀₁ ht
  obtain ⟨M, hM0, hSM'⟩ := hz.exists_abs_fst_deriv_le h₀₁ h₀₂
  set S' : ℝ → ℝ := fun t => p.γ * (z t).1 * (1 - (z t).1 / p.K) -
    p.m / p.y * (z t).2 * (z t).1 / (p.a + (z t).1) with hS'
  have hSM : ∀ t, 0 ≤ t → |S' t| ≤ M := hSM'
  have hSw : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => (z s).1) (S' t) (Ici 0) t := fun t ht =>
    (hz.hasDerivAt_fst ht).hasDerivWithinAt
  -- near `λ`, the prey density decreases at rate at least `κ`
  have hstr : ∀ t, 0 ≤ t → |(z t).1 - p.lam| ≤ η → S' t ≤ -κ := fun t ht h =>
    hstrip _ _ h (hx t ht).le (hcon t ht)
  -- barriers: below a level `ℓ ∈ [λ - η, λ + η / 2]`, the prey density stays below it
  have hbar : ∀ ℓ, p.lam - η ≤ ℓ → ℓ ≤ p.lam + η / 2 → ∀ t₀, 0 ≤ t₀ → (z t₀).1 ≤ ℓ →
      ∀ t, t₀ ≤ t → (z t).1 ≤ ℓ := by
    intro ℓ hℓ₁ hℓ₂ t₀ ht₀ hS₀ t ht
    have key := MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici
      (f := fun s => (z (t₀ + s)).1) (f' := fun s => S' (t₀ + s)) (c := ℓ) (L := 2 * M / η)
      (fun s hs => HasDerivAt.comp_const_add t₀ s (hz.hasDerivAt_fst (by linarith)))
      (by simpa using hS₀) (fun s hs h1 h2 => by
        by_cases hin : (z (t₀ + s)).1 ≤ p.lam + η
        · have h3 := hstr (t₀ + s) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
          have h4 : 0 ≤ 2 * M / η * ((z (t₀ + s)).1 - ℓ) :=
            mul_nonneg (div_nonneg (mul_nonneg zero_le_two hM0) hη.le) (by linarith)
          change S' (t₀ + s) ≤ 2 * M / η * ((z (t₀ + s)).1 - ℓ)
          linarith
        · push Not at hin
          have h3 := (abs_le.1 (hSM (t₀ + s) (by linarith))).2
          have h4 : M ≤ 2 * M / η * ((z (t₀ + s)).1 - ℓ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hη]
            nlinarith
          change S' (t₀ + s) ≤ 2 * M / η * ((z (t₀ + s)).1 - ℓ)
          linarith) (t - t₀) (by linarith)
    simpa using key
  -- the logarithms of the densities
  have hlogx : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Real.log (z s).2)
      (p.m * (z t).1 / (p.a + (z t).1) - p.D₀) (Ici 0) t := fun t ht => by
    have := ((hz.hasDerivAt_snd ht).log (hx t ht).ne').hasDerivWithinAt (s := Ici 0)
    convert this using 1
    field_simp [(hx t ht).ne']
  -- the rate `m S / (a + S) - D₀` has the sign of `S - λ`
  have hrate : ∀ t, 0 ≤ t → p.m * (z t).1 / (p.a + (z t).1) - p.D₀ =
      p.m * p.a * ((z t).1 - p.lam) / ((p.a + (z t).1) * (p.a + p.lam)) := fun t ht =>
    p.rate_sub_eq hm (add_pos ha (hS t ht))
  by_cases hall : ∀ t, 0 ≤ t → p.lam < (z t).1
  · -- the prey density stays above `λ + η / 2`
    have hup : ∀ t, 0 ≤ t → p.lam + η / 2 < (z t).1 := by
      intro t₂ ht₂
      by_contra hle
      push Not at hle
      have hb := hbar (p.lam + η / 2) (by linarith) le_rfl t₂ ht₂ hle
      have hT : t₂ ≤ t₂ + η / κ := by have := div_pos hη hκ; linarith
      have hdec := le_sub_of_deriv_le (c := κ) ht₂ hT hSw fun τ hτ =>
        hstr τ (ht₂.trans hτ.1) (abs_le.2 ⟨by linarith [hall τ (ht₂.trans hτ.1)],
          by linarith [hb τ hτ.1]⟩)
      have h1 := hall (t₂ + η / κ) (ht₂.trans hT)
      have heq : κ * (t₂ + η / κ - t₂) = η := by field_simp; ring
      linarith
    -- so the predator grows exponentially, against the bound `x ≤ y C`
    set r := p.m * p.a * (η / 2) / ((p.a + p.lam + η / 2) * (p.a + p.lam)) with hr
    have hrpos : 0 < r := by positivity
    have hgrow : ∀ t, 0 ≤ t → Real.log (z 0).2 + r * t ≤ Real.log (z t).2 := fun t ht => by
      have := le_sub_of_deriv_le (f := fun s => -Real.log (z s).2) (c := r) le_rfl ht
        (fun τ hτ => (hlogx τ hτ).neg) fun τ hτ => by
          have hSτ := hup τ hτ.1
          rw [hrate τ hτ.1]
          have hSpos := hS τ hτ.1
          have h1 : r ≤ p.m * p.a * ((z τ).1 - p.lam) / ((p.a + (z τ).1) * (p.a + p.lam)) := by
            rw [hr, div_le_div_iff₀ (by positivity) (by positivity)]
            have h2 : p.m * p.a * ((z τ).1 - p.lam) * ((p.a + p.lam + η / 2) * (p.a + p.lam)) -
                p.m * p.a * (η / 2) * ((p.a + (z τ).1) * (p.a + p.lam)) =
                p.m * p.a * (p.a + p.lam) * (p.a + p.lam) * ((z τ).1 - p.lam - η / 2) := by ring
            have h3 : 0 ≤ p.m * p.a * (p.a + p.lam) * (p.a + p.lam) * ((z τ).1 - p.lam - η / 2) :=
              mul_nonneg (by positivity) (by linarith)
            linarith
          linarith
      simp only [sub_zero] at this
      linarith
    have hXpos : 0 < p.y * C := (hx 0 le_rfl).trans_le (hxX 0 le_rfl)
    set T := (Real.log (p.y * C) - Real.log (z 0).2) / r + 1 with hT
    have hT0 : 0 ≤ T := by
      have : Real.log (z 0).2 ≤ Real.log (p.y * C) :=
        Real.log_le_log (hx 0 le_rfl) (hxX 0 le_rfl)
      have := div_nonneg (sub_nonneg.2 this) hrpos.le
      linarith
    have h1 := hgrow T hT0
    have h2 : Real.log (z T).2 ≤ Real.log (p.y * C) := Real.log_le_log (hx T hT0) (hxX T hT0)
    have h3 : r * T = Real.log (p.y * C) - Real.log (z 0).2 + r := by
      rw [hT]; field_simp
    linarith
  · push Not at hall
    obtain ⟨t₀, ht₀, hle⟩ := hall
    have hb₀ := hbar p.lam (by linarith) (by linarith) t₀ ht₀ hle
    -- some later time has `S ≤ λ - η`, and then `S ≤ λ - η` for ever
    obtain ⟨t₁, ht₁, hS₁⟩ : ∃ t₁, t₀ ≤ t₁ ∧ (z t₁).1 ≤ p.lam - η := by
      by_contra hno
      push Not at hno
      have hT : t₀ ≤ t₀ + 2 * η / κ := by have := div_pos (mul_pos two_pos hη) hκ; linarith
      have hdec := le_sub_of_deriv_le (c := κ) ht₀ hT hSw fun τ hτ =>
        hstr τ (ht₀.trans hτ.1) (abs_le.2 ⟨by linarith [hno τ hτ.1], by linarith [hb₀ τ hτ.1]⟩)
      have h1 := hno (t₀ + 2 * η / κ) hT
      have heq : κ * (t₀ + 2 * η / κ - t₀) = 2 * η := by field_simp; ring
      linarith
    have ht₁0 : 0 ≤ t₁ := ht₀.trans ht₁
    have hb₁ := hbar (p.lam - η) le_rfl (by linarith) t₁ ht₁0 hS₁
    -- the predator decays exponentially
    set r := p.m * p.a * η / ((p.a + p.lam) * (p.a + p.lam)) with hr
    have hrpos : 0 < r := by positivity
    have hdecay : ∀ t, t₁ ≤ t → Real.log (z t).2 ≤ Real.log (z t₁).2 - r * (t - t₁) :=
      fun t ht => le_sub_of_deriv_le (c := r) ht₁0 ht hlogx fun τ hτ => by
        have hSτ := hb₁ τ hτ.1
        have hpos := hS τ (ht₁0.trans hτ.1)
        rw [hrate τ (ht₁0.trans hτ.1)]
        have h1 : p.m * p.a * ((z τ).1 - p.lam) / ((p.a + (z τ).1) * (p.a + p.lam)) ≤
            p.m * p.a * (-η) / ((p.a + p.lam) * (p.a + p.lam)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h2 : p.m * p.a * (-η) * ((p.a + (z τ).1) * (p.a + p.lam)) -
              p.m * p.a * ((z τ).1 - p.lam) * ((p.a + p.lam) * (p.a + p.lam)) =
              p.m * p.a * (p.a + p.lam) *
                ((p.lam - (z τ).1 - η) * (p.a + p.lam) + η * (p.lam - (z τ).1)) := by ring
          have h3 : 0 ≤ p.m * p.a * (p.a + p.lam) *
              ((p.lam - (z τ).1 - η) * (p.a + p.lam) + η * (p.lam - (z τ).1)) :=
            mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) (by positivity))
              (mul_nonneg hη.le (by linarith)))
          linarith
        have h2 : p.m * p.a * (-η) / ((p.a + p.lam) * (p.a + p.lam)) = -r := by
          rw [hr]; ring
        linarith
    -- so eventually `x ≤ ε₀`, and then the prey grows exponentially, against `S ≤ λ - η`
    have hKl : 0 < 1 - p.lam / p.K := by rw [sub_pos, div_lt_one hK]; exact h₁
    set ε₀ := p.a * p.y * p.γ * (1 - p.lam / p.K) / (2 * p.m) with hε₀
    have hε₀pos : 0 < ε₀ := by positivity
    set T₁ := t₁ + max 0 ((Real.log (z t₁).2 - Real.log ε₀) / r) with hT₁
    have hT₁ : t₁ ≤ T₁ := by have := le_max_left 0 ((Real.log (z t₁).2 - Real.log ε₀) / r); linarith
    have hxsmall : ∀ t, T₁ ≤ t → (z t).2 ≤ ε₀ := fun t ht => by
      have h1 := hdecay t (hT₁.trans ht)
      have h2 : Real.log (z t).2 ≤ Real.log ε₀ := by
        have h3 : (Real.log (z t₁).2 - Real.log ε₀) / r ≤ t - t₁ := by
          have := le_max_right 0 ((Real.log (z t₁).2 - Real.log ε₀) / r)
          linarith
        have h4 : r * ((Real.log (z t₁).2 - Real.log ε₀) / r) =
            Real.log (z t₁).2 - Real.log ε₀ := by field_simp
        have h5 := mul_le_mul_of_nonneg_left h3 hrpos.le
        linarith
      exact (Real.log_le_log_iff (hx t (ht₁0.trans (hT₁.trans ht))) hε₀pos).1 h2
    have hT₁0 : 0 ≤ T₁ := ht₁0.trans hT₁
    set ρ := p.γ * (1 - p.lam / p.K) / 2 with hρ
    have hρpos : 0 < ρ := by positivity
    have hlogS : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => -Real.log (z s).1)
        (-(p.γ * (1 - (z t).1 / p.K) - p.m / p.y * (z t).2 / (p.a + (z t).1))) (Ici 0) t :=
      fun t ht => by
        have := (((hz.hasDerivAt_fst ht).log (hS t ht).ne').neg).hasDerivWithinAt (s := Ici 0)
        convert this using 1
        have := hS t ht
        have := add_pos ha (hS t ht)
        field_simp
    have hgrowS : ∀ t, T₁ ≤ t → Real.log (z T₁).1 + ρ * (t - T₁) ≤ Real.log (z t).1 :=
      fun t ht => by
        have := le_sub_of_deriv_le (f := fun s => -Real.log (z s).1) (c := ρ) hT₁0 ht hlogS
          fun τ hτ => by
            have hτ0 : 0 ≤ τ := hT₁0.trans hτ.1
            have hSτ := hS τ hτ0
            have hSle := hb₁ τ (hT₁.trans hτ.1)
            have hxτ := hx τ hτ0
            have hxe := hxsmall τ hτ.1
            have h2 : p.γ * (1 - p.lam / p.K) ≤ p.γ * (1 - (z τ).1 / p.K) := by
              have : (z τ).1 / p.K ≤ p.lam / p.K := div_le_div_of_nonneg_right (by linarith) hK.le
              nlinarith
            have h3 : p.m / p.y * (z τ).2 / (p.a + (z τ).1) ≤ ρ := by
              rw [div_le_iff₀ (by positivity)]
              have h4 : p.m / p.y * (z τ).2 ≤ p.m / p.y * ε₀ :=
                mul_le_mul_of_nonneg_left hxe (by positivity)
              have h5 : p.m / p.y * ε₀ = ρ * p.a := by
                rw [hε₀, hρ]; field_simp
              have h6 : ρ * p.a ≤ ρ * (p.a + (z τ).1) :=
                mul_le_mul_of_nonneg_left (by linarith) hρpos.le
              linarith
            linarith
        beta_reduce at this
        linarith
    have hlt : Real.log (z T₁).1 < Real.log p.lam :=
      Real.log_lt_log (hS T₁ hT₁0) (by linarith [hb₁ T₁ hT₁])
    set t₂ := T₁ + (Real.log p.lam - Real.log (z T₁).1) / ρ with ht₂
    have ht₂' : T₁ ≤ t₂ := by have := div_pos (sub_pos.2 hlt) hρpos; linarith
    have h1 := hgrowS t₂ ht₂'
    have h2 : ρ * (t₂ - T₁) = Real.log p.lam - Real.log (z T₁).1 := by rw [ht₂]; field_simp; ring
    have h3 : Real.log (z t₂).1 < Real.log p.lam :=
      Real.log_lt_log (hS t₂ (hT₁0.trans ht₂')) (by linarith [hb₁ t₂ (hT₁.trans ht₂')])
    linarith

-- For `S > 0`, `λ > 0` and `u ≤ λ`,
-- `(S - λ) ((S - λ) (u - S) + 2 λ g(λ, S)) ≤ -(S - λ)⁴ / (S + λ)`, with the Volterra function
-- `g(λ, S) = S - λ - λ log (S / λ)`.
theorem sub_mul_coexistence_le {lam u S : ℝ} (hl : 0 < lam) (hS : 0 < S) (hu : u ≤ lam) :
    (S - lam) * ((S - lam) * (u - S) + 2 * lam * volterra lam S) ≤
      -((S - lam) ^ 4 / (S + lam)) := by
  have hSl : 0 < S + lam := by linarith
  -- the Padé bounds for `log`, from Mathlib's `Real.le_log_one_add_of_nonneg`
  have hge : ∀ s : ℝ, 1 ≤ s → 2 * (s - 1) / (s + 1) ≤ Real.log s := fun s hs => by
    convert Real.le_log_one_add_of_nonneg (sub_nonneg.2 hs) using 1 <;> ring_nf
  have hle : ∀ s : ℝ, 0 < s → s ≤ 1 → Real.log s ≤ 2 * (s - 1) / (s + 1) := fun s hs0 hs => by
    have h := hge s⁻¹ ((one_le_inv₀ hs0).2 hs)
    rw [Real.log_inv] at h
    have heq : 2 * (s⁻¹ - 1) / (s⁻¹ + 1) = -(2 * (s - 1) / (s + 1)) := by
      have : s + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [heq] at h
    linarith
  -- `(S - λ) log (S / λ) ≥ 2 (S - λ)² / (S + λ)`
  have hlog : 2 * (S - lam) ^ 2 / (S + lam) ≤ (S - lam) * Real.log (S / lam) := by
    have hs : 0 < S / lam := div_pos hS hl
    have heq : 2 * (S / lam - 1) / (S / lam + 1) = 2 * (S - lam) / (S + lam) := by
      field_simp
    have hsq : 2 * (S - lam) ^ 2 / (S + lam) = (S - lam) * (2 * (S - lam) / (S + lam)) := by
      ring
    rw [hsq]
    rcases le_total lam S with h | h
    · have h1 : 1 ≤ S / lam := by rw [le_div_iff₀ hl]; linarith
      have := hge _ h1
      rw [heq] at this
      exact mul_le_mul_of_nonneg_left this (by linarith)
    · have h1 : S / lam ≤ 1 := by rw [div_le_iff₀ hl]; linarith
      have := hle _ hs h1
      rw [heq] at this
      exact mul_le_mul_of_nonpos_left this (by linarith)
  -- `(S - λ)² (u - S) ≤ -(S - λ)³`
  have h1 : (S - lam) * ((S - lam) * (u - S)) ≤ -(S - lam) ^ 3 := by
    have : (S - lam) * ((S - lam) * (u - S)) + (S - lam) ^ 3 = (S - lam) ^ 2 * (u - lam) := by
      ring
    have : (S - lam) ^ 2 * (u - lam) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    linarith
  have h2 : -(S - lam) ^ 3 + 2 * lam * (S - lam) ^ 2 -
      2 * lam ^ 2 * (2 * (S - lam) ^ 2 / (S + lam)) = -((S - lam) ^ 4 / (S + lam)) := by
    field_simp
    ring
  have h3 : 2 * lam ^ 2 * (2 * (S - lam) ^ 2 / (S + lam)) ≤
      2 * lam ^ 2 * ((S - lam) * Real.log (S / lam)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hv : volterra lam S = S - lam - lam * Real.log (S / lam) := rfl
  have h4 : (S - lam) * ((S - lam) * (u - S) + 2 * lam * volterra lam S) =
      (S - lam) * ((S - lam) * (u - S)) + 2 * lam * (S - lam) ^ 2 -
        2 * lam ^ 2 * ((S - lam) * Real.log (S / lam)) := by
    rw [hv]
    ring
  linarith

-- Along a solution, at a time with positive densities, with `θ = 2 λ γ (a + λ) / (a m K)`, the
-- function `U(S, x) = x^θ (θ (θ + 1) y a / (a + λ) · g(λ, S) - (θ + 1) x* + θ x)` has the
-- derivative
-- `x^θ θ (θ + 1) γ y a / (K (a + λ) (a + S)) · (S - λ) ((S - λ) (K - a - λ - S) + 2 λ g(λ, S))`.
theorem IsSolution.hasDerivAt_coexistenceLyapunov (hm : p.D₀ < p.m) {θ : ℝ}
    (hθ : θ = 2 * p.lam * p.γ * (p.a + p.lam) / (p.a * p.m * p.K)) (hz : p.IsSolution z) {t : ℝ}
    (ht : 0 ≤ t) (hS : 0 < (z t).1) (hx : 0 < (z t).2) :
    HasDerivAt (fun s => (z s).2 ^ θ * (θ * (θ + 1) * p.y * (p.a / (p.a + p.lam)) *
        volterra p.lam (z s).1 - (θ + 1) * p.coexistenceEq.2 + θ * (z s).2))
      ((z t).2 ^ θ * (θ * (θ + 1) * p.γ * p.y * p.a / (p.K * (p.a + p.lam) * (p.a + (z t).1))) *
        (((z t).1 - p.lam) * (((z t).1 - p.lam) * (p.K - p.a - p.lam - (z t).1) +
          2 * p.lam * volterra p.lam (z t).1))) t := by
  have hl0 := p.lam_pos hm
  have ha := p.a_pos
  have hm0 := p.m_pos
  have hy := p.y_pos
  have hγ := p.γ_pos
  have hK := p.K_pos
  have h1 := hz.hasDerivAt_fst ht
  have h2 := hz.hasDerivAt_snd ht
  have hE := h2.rpow_const (p := θ) (Or.inl hx.ne')
  have hg := (hasDerivAt_volterra hl0.ne' hS.ne').comp t h1
  have hH := ((hg.const_mul (θ * (θ + 1) * p.y * (p.a / (p.a + p.lam)))).sub_const
    ((θ + 1) * p.coexistenceEq.2)).add (h2.const_mul θ)
  have hU := hE.mul hH
  convert hU using 1
  · funext s
    simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply]
  · simp only [Pi.add_apply, Function.comp_apply]
    rw [Real.rpow_sub_one hx.ne']
    have hD : p.D₀ = p.m * p.lam / (p.a + p.lam) := by
      have := p.rate_sub_eq hm (S := p.lam) (add_pos ha hl0)
      rw [sub_self, mul_zero, zero_div, sub_eq_zero] at this
      exact this.symm
    have hxs : p.coexistenceEq.2 = p.γ * p.y / p.m * (1 - p.lam / p.K) * (p.a + p.lam) := rfl
    rw [hD, hxs]
    generalize (z t).2 ^ θ = E
    generalize volterra p.lam (z t).1 = V
    have hS' := hS.ne'
    have hx' := hx.ne'
    have haS : p.a + (z t).1 ≠ 0 := (add_pos ha hS).ne'
    have hal : p.a + p.lam ≠ 0 := (add_pos ha hl0).ne'
    generalize (z t).1 = S at hS' haS ⊢
    generalize (z t).2 = x at hx' ⊢
    subst hθ
    field_simp
    ring

end Coexistence

/-- **Case (ii): convergence to the coexistence equilibrium at or below the Hopf threshold.** For
positive parameters with `m > D₀` and `λ < K ≤ a + 2λ`, the coexistence equilibrium `(λ, x*)` has
both coordinates positive and every solution on `[0, ∞)` with `S(0) > 0` and `x(0) > 0` converges
to it.

The source's version: for `λ < K ≤ a + 2λ`, `(λ, x*)` is asymptotically stable and every solution
with positive initial densities converges to it.

Source: case (ii) as listed by K.-S. Cheng, "Uniqueness of a limit cycle for a predator-prey
system", SIAM J. Math. Anal. 12 (1981) 541–548, §1, among the results of S. B. Hsu, S. P. Hubbell
and P. Waltman, "Competing predators", SIAM J. Appl. Math. 35 (1978) 617–625, and "A contribution
to the theory of competing predators", Ecol. Monogr. 48 (1978) 337–349. The proof uses the
Lyapunov function
`V(S, x) = x^θ ∫_λ^S (p(σ) - D₀) / p(σ) dσ + (1 / y) ∫_{x*}^x η^(θ - 1) (η - x*) dη`, with
`p(S) = m S / (a + S)` and a constant `θ > 0`, of A. Ardito and P. Ricciardi, "Lyapunov functions
for a generalized Gause-type model", J. Math. Biol. 33 (1995) 816–828, as presented in S.-B. Hsu,
"A survey of constructing Lyapunov functions for mathematical models in population biology",
Taiwanese J. Math. 9 (2005) 151–173, §3, (3.4), which is printed there for the conversion constant
`c = 1`, its second integral carrying here the factor `c = 1 / y`; the choice
`θ = 2 λ γ (a + λ) / (a m K)`, which makes `V` nonincreasing along solutions when `K ≤ a + 2λ`,
the persistence of the predator and the convergence argument are derived here. -/
theorem tendsto_coexistenceEq (hm : p.D₀ < p.m) (h₁ : p.lam < p.K)
    (h₂ : p.K ≤ p.a + 2 * p.lam) :
    0 < p.coexistenceEq.1 ∧ 0 < p.coexistenceEq.2 ∧
      ∀ z : ℝ → ℝ × ℝ, p.IsSolution z → 0 < (z 0).1 → 0 < (z 0).2 →
        Tendsto z atTop (𝓝 p.coexistenceEq) := by
  refine ⟨p.lam_pos hm, p.coexistenceEq_snd_pos hm h₁, fun z hz h₀₁ h₀₂ => ?_⟩
  open MathlibExt.Analysis.ODE.BarrierDissipation MathlibExt.Biology.Epidemiology.SEIRVital in
  have hl0 := p.lam_pos hm
  have ha := p.a_pos
  have hm0 := p.m_pos
  have hy := p.y_pos
  have hγ := p.γ_pos
  have hK := p.K_pos
  have hD := p.D₀_pos
  have hxs : 0 < p.coexistenceEq.2 := p.coexistenceEq_snd_pos hm h₁
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = 2 * p.lam * p.γ * (p.a + p.lam) / (p.a * p.m * p.K) :=
    ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; positivity
  set xs := p.coexistenceEq.2 with hxsdef
  have hS : ∀ t, 0 ≤ t → 0 < (z t).1 := fun t ht => hz.fst_pos h₀₁ ht
  have hx : ∀ t, 0 ≤ t → 0 < (z t).2 := fun t ht => hz.snd_pos h₀₁ h₀₂ ht
  -- bounds: `S ≤ B`, `x ≤ y C`, `|S'| ≤ M`, `|x'| ≤ M₂`
  set B := max (z 0).1 p.K with hB
  set C := max ((z 0).1 + (z 0).2 / p.y) (p.K * (p.γ + p.D₀) ^ 2 / (4 * p.γ * p.D₀)) with hC
  have hKB : p.K ≤ B := le_max_right _ _
  have hBpos : 0 < B := hK.trans_le hKB
  have hSB : ∀ t, 0 ≤ t → (z t).1 ≤ B := fun t ht => hz.fst_le_max h₀₁ h₀₂ ht
  have hxX : ∀ t, 0 ≤ t → (z t).2 ≤ p.y * C := fun t ht => hz.snd_le_mul_max h₀₁ ht
  have hCpos : 0 < C := by
    have := hxX 0 le_rfl
    have := hx 0 le_rfl
    by_contra hc
    push Not at hc
    nlinarith
  obtain ⟨M, -, hSM'⟩ := hz.exists_abs_fst_deriv_le h₀₁ h₀₂
  set S' : ℝ → ℝ := fun t => p.γ * (z t).1 * (1 - (z t).1 / p.K) -
    p.m / p.y * (z t).2 * (z t).1 / (p.a + (z t).1) with hS'
  have hSw : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => (z s).1) (S' t) (Ici 0) t := fun t ht =>
    (hz.hasDerivAt_fst ht).hasDerivWithinAt
  have hSM : ∀ t, 0 ≤ t → |S' t| ≤ M := hSM'
  -- the Lyapunov function `U = x^θ (θ (θ + 1) y a / (a + λ) · g(λ, S) - (θ + 1) x* + θ x)`
  set H : ℝ → ℝ := fun t => θ * (θ + 1) * p.y * (p.a / (p.a + p.lam)) * volterra p.lam (z t).1 -
    (θ + 1) * xs + θ * (z t).2 with hH
  set U : ℝ → ℝ := fun t => (z t).2 ^ θ * H t with hU
  set Q : ℝ → ℝ := fun t => ((z t).1 - p.lam) * (((z t).1 - p.lam) * (p.K - p.a - p.lam - (z t).1) +
    2 * p.lam * volterra p.lam (z t).1) with hQ
  set U' : ℝ → ℝ := fun t => (z t).2 ^ θ *
    (θ * (θ + 1) * p.γ * p.y * p.a / (p.K * (p.a + p.lam) * (p.a + (z t).1))) * Q t with hU'
  have hUd : ∀ t, 0 ≤ t → HasDerivWithinAt U (U' t) (Ici 0) t := fun t ht =>
    (hz.hasDerivAt_coexistenceLyapunov hm hθdef ht (hS t ht) (hx t ht)).hasDerivWithinAt
  have hQle : ∀ t, 0 ≤ t → Q t ≤ -(((z t).1 - p.lam) ^ 4 / ((z t).1 + p.lam)) := fun t ht =>
    sub_mul_coexistence_le hl0 (hS t ht) (by linarith)
  have hcoef : ∀ t, 0 ≤ t →
      0 < (z t).2 ^ θ * (θ * (θ + 1) * p.γ * p.y * p.a / (p.K * (p.a + p.lam) * (p.a + (z t).1))) :=
    fun t ht => mul_pos (Real.rpow_pos_of_pos (hx t ht) θ) (by have := hS t ht; positivity)
  have hU'le : ∀ t, 0 ≤ t → U' t ≤ 0 := fun t ht => by
    have h1 := hQle t ht
    have h2 : 0 ≤ ((z t).1 - p.lam) ^ 4 / ((z t).1 + p.lam) := by
      have := hS t ht; positivity
    exact mul_nonpos_of_nonneg_of_nonpos (hcoef t ht).le (by linarith)
  have hanti : AntitoneOn U (Ici 0) := by
    intro s hs t _ hst
    have := le_sub_of_deriv_le (c := 0) hs hst hUd fun τ hτ => by
      have := hU'le τ (hs.trans hτ.1); linarith
    linarith
  -- persistence: `U` becomes negative
  obtain ⟨t₀, ht₀, hG₀⟩ := hz.exists_below_axisLevel hm h₁ hθ h₀₁ h₀₂
  have hHG : ∀ t, H t = θ * (θ + 1) * p.y * (p.a / (p.a + p.lam) * volterra p.lam (z t).1 -
      xs / (p.y * θ) + (z t).2 / (p.y * (θ + 1))) := fun t => by
    simp only [hH]
    field_simp
  have hH₀ : H t₀ < 0 := by
    rw [hHG]
    exact mul_neg_of_pos_of_neg (by positivity) hG₀
  set ν := -U t₀ with hν
  have hνpos : 0 < ν := by
    have : U t₀ < 0 := mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (hx t₀ ht₀) θ) hH₀
    linarith
  have hUν : ∀ t, t₀ ≤ t → U t ≤ -ν := fun t ht => by
    have := hanti ht₀ (ht₀.trans ht) ht
    linarith
  -- `H ≥ -(θ + 1) x*`
  have hHlow : ∀ t, 0 ≤ t → -((θ + 1) * xs) ≤ H t := fun t ht => by
    have h1 : 0 ≤ θ * (θ + 1) * p.y * (p.a / (p.a + p.lam)) * volterra p.lam (z t).1 :=
      mul_nonneg (by positivity) (volterra_nonneg hl0 (hS t ht))
    have h2 : 0 ≤ θ * (z t).2 := mul_nonneg hθ.le (hx t ht).le
    simp only [hH]
    linarith
  -- after `t₀`, `x^θ ≥ e`
  set e := ν / ((θ + 1) * xs) with he
  have hepos : 0 < e := by positivity
  have hE : ∀ t, t₀ ≤ t → e ≤ (z t).2 ^ θ := fun t ht => by
    have ht0 : 0 ≤ t := ht₀.trans ht
    have hEpos : 0 < (z t).2 ^ θ := Real.rpow_pos_of_pos (hx t ht0) θ
    have h1 : (z t).2 ^ θ * (-((θ + 1) * xs)) ≤ U t :=
      mul_le_mul_of_nonneg_left (hHlow t ht0) hEpos.le
    have h2 := hUν t ht
    rw [he, div_le_iff₀ (by positivity)]
    linarith
  -- `U` is bounded below
  have hUm : ∀ t, t₀ ≤ t → -((p.y * C) ^ θ * ((θ + 1) * xs)) ≤ U t := fun t ht => by
    have ht0 : 0 ≤ t := ht₀.trans ht
    have hEle : (z t).2 ^ θ ≤ (p.y * C) ^ θ :=
      Real.rpow_le_rpow (hx t ht0).le (hxX t ht0) hθ.le
    have h1 : (z t).2 ^ θ * (-((θ + 1) * xs)) ≤ U t :=
      mul_le_mul_of_nonneg_left (hHlow t ht0) (Real.rpow_pos_of_pos (hx t ht0) θ).le
    have h2 : (p.y * C) ^ θ * (-((θ + 1) * xs)) ≤ (z t).2 ^ θ * (-((θ + 1) * xs)) :=
      mul_le_mul_of_nonpos_right hEle (by have := mul_pos (add_pos hθ one_pos) hxs; linarith)
    linarith
  -- dissipation after `t₀`: `U' ≤ -c₀ (S - λ)⁴`
  set kB := θ * (θ + 1) * p.γ * p.y * p.a / (p.K * (p.a + p.lam) * (p.a + B)) with hkB
  have hkBpos : 0 < kB := by positivity
  set c₀ := e * kB / (B + p.lam) with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  have hdis : ∀ t, t₀ ≤ t → U' t ≤ -(c₀ * ((z t).1 - p.lam) ^ 4) := fun t ht => by
    have ht0 : 0 ≤ t := ht₀.trans ht
    have hSt := hS t ht0
    have hSBt := hSB t ht0
    have hk : kB ≤ θ * (θ + 1) * p.γ * p.y * p.a / (p.K * (p.a + p.lam) * (p.a + (z t).1)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hX : -(((z t).1 - p.lam) ^ 4 / ((z t).1 + p.lam)) ≤
        -(((z t).1 - p.lam) ^ 4 / (B + p.lam)) := by
      rw [neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hX0 : -(((z t).1 - p.lam) ^ 4 / ((z t).1 + p.lam)) ≤ 0 := by
      have : 0 ≤ ((z t).1 - p.lam) ^ 4 / ((z t).1 + p.lam) := by positivity
      linarith
    have hEk : e * kB ≤ (z t).2 ^ θ *
        (θ * (θ + 1) * p.γ * p.y * p.a / (p.K * (p.a + p.lam) * (p.a + (z t).1))) :=
      mul_le_mul (hE t ht) hk hkBpos.le (Real.rpow_pos_of_pos (hx t ht0) θ).le
    have h1 := mul_le_mul_of_nonneg_left (hQle t ht0) (hcoef t ht0).le
    have h2 := mul_le_mul_of_nonpos_right hEk hX0
    have h3 := mul_le_mul_of_nonneg_left hX (mul_pos hepos hkBpos).le
    have h4 : e * kB * -(((z t).1 - p.lam) ^ 4 / (B + p.lam)) = -(c₀ * ((z t).1 - p.lam) ^ 4) := by
      rw [hc₀]
      field_simp
    have h5 : U' t = (z t).2 ^ θ *
        (θ * (θ + 1) * p.γ * p.y * p.a / (p.K * (p.a + p.lam) * (p.a + (z t).1))) * Q t := rfl
    rw [h5]
    linarith
  -- the prey density tends to `λ`
  have hSl : Tendsto (fun t => (z t).1) atTop (𝓝 p.lam) := by
    have hg := tendsto_zero_of_dissipation (W := U) (g := fun t => |(z t).1 - p.lam|) (t₀ := t₀)
      (M := M) (m := -((p.y * C) ^ θ * ((θ + 1) * xs)))
      (hanti.mono (Ici_subset_Ici.2 ht₀)) hUm (fun _ _ => abs_nonneg _) (fun s t hs hst => ?_)
      (fun ε hε => ?_)
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Real.norm_eq_abs] using hg
    · have hs0 : 0 ≤ s := ht₀.trans hs
      have h1 := abs_sub_abs_le_abs_sub ((z t).1 - p.lam) ((z s).1 - p.lam)
      have h2 := norm_sub_le_of_deriv (f := fun s => (z s).1) (f' := S') hSw
        (fun τ hτ => by rw [Real.norm_eq_abs]; exact hSM τ hτ) hs0 hst
      rw [Real.norm_eq_abs] at h2
      have h3 : (z t).1 - p.lam - ((z s).1 - p.lam) = (z t).1 - (z s).1 := by ring
      rw [h3] at h1
      linarith
    · refine ⟨c₀ * ε ^ 4, by positivity, fun s t hs hst hgε => ?_⟩
      exact le_sub_of_deriv_le (ht₀.trans hs) hst hUd fun τ hτ => by
        have h1 := hdis τ (hs.trans hτ.1)
        have h2 : ε ^ 4 ≤ ((z τ).1 - p.lam) ^ 4 := by
          rw [← (show Even 4 from ⟨2, rfl⟩).pow_abs ((z τ).1 - p.lam)]
          exact pow_le_pow_left₀ hε.le (hgε τ hτ) 4
        have h3 := mul_le_mul_of_nonneg_left h2 hc₀pos.le
        linarith
  -- the predator density tends to `x*`
  have hxx : Tendsto (fun t => (z t).2) atTop (𝓝 xs) := by
    have hf₁ : Tendsto (fun t => p.γ * (z t).1 * (1 - (z t).1 / p.K)) atTop
        (𝓝 (p.D₀ * xs / p.y)) := by
      rw [hxsdef, ← p.logistic_lam hm]
      exact (hSl.const_mul p.γ).mul ((hSl.div_const p.K).const_sub 1)
    have hf₂ : Tendsto (fun t => p.m * (z t).1 / (p.a + (z t).1) - p.D₀) atTop (𝓝 0) := by
      have h := ((hSl.const_mul p.m).div (hSl.const_add p.a) (add_pos ha hl0).ne').sub_const p.D₀
      have hD' : p.m * p.lam / (p.a + p.lam) - p.D₀ = 0 := by
        have := p.rate_sub_eq hm (S := p.lam) (add_pos ha hl0)
        rwa [sub_self, mul_zero, zero_div] at this
      rwa [hD'] at h
    set X' : ℝ → ℝ := fun t => (z t).2 * (p.m * (z t).1 / (p.a + (z t).1) - p.D₀) with hX'
    have hxw : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => (z s).2) (X' t) (Ici 0) t := fun t ht =>
      (hz.hasDerivAt_snd ht).hasDerivWithinAt
    set M₂ := p.y * C * (p.m + p.D₀) + 1 with hM₂
    have hM₂pos : 0 < M₂ := by
      have := mul_pos (mul_pos hy hCpos) (add_pos hm0 hD)
      linarith
    have hXM : ∀ t, 0 ≤ t → ‖X' t‖ ≤ M₂ := fun t ht => by
      have hSt := hS t ht
      have hxt := hx t ht
      have hp0 : 0 ≤ p.m * (z t).1 / (p.a + (z t).1) := by positivity
      have hp1 : p.m * (z t).1 / (p.a + (z t).1) ≤ p.m := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have habs : |p.m * (z t).1 / (p.a + (z t).1) - p.D₀| ≤ p.m + p.D₀ :=
        abs_le.2 ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hxt]
      have := mul_le_mul (hxX t ht) habs (abs_nonneg _) (by positivity)
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    set κ := p.D₀ * ε / (4 * p.y) with hκ
    have hκpos : 0 < κ := by positivity
    set δ := ε / (2 * M₂) with hδ
    have hδpos : 0 < δ := by positivity
    have hκδ : 0 < κ * δ := mul_pos hκpos hδpos
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hf₁ (κ / 2) (by positivity)
    have hC2 : 0 < 2 * (C + 1) := by linarith
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hf₂ (κ / (2 * (C + 1))) (div_pos hκpos hC2)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hSl (κ * δ / 4) (by positivity)
    refine ⟨max (max N₁ N₂) (max N₃ 0), fun t ht => ?_⟩
    have htN₁ : N₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have htN₂ : N₂ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    have htN₃ : N₃ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
    have ht0 : 0 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
    by_contra hfar
    push Not at hfar
    rw [Real.dist_eq] at hfar
    -- on `[t, ∞)`, `S' = (D₀ / y) (x* - x) + r` with `|r| < κ`
    have hr : ∀ τ, t ≤ τ → |(p.γ * (z τ).1 * (1 - (z τ).1 / p.K) - p.D₀ * xs / p.y) -
        (z τ).2 / p.y * (p.m * (z τ).1 / (p.a + (z τ).1) - p.D₀)| < κ := fun τ hτ => by
      have hτ0 : 0 ≤ τ := ht0.trans hτ
      have h1 := hN₁ τ (htN₁.trans hτ)
      have h2 := hN₂ τ (htN₂.trans hτ)
      rw [Real.dist_eq] at h1 h2
      rw [sub_zero] at h2
      have hxy : (z τ).2 / p.y ≤ C := by
        rw [div_le_iff₀ hy]; linarith [hxX τ hτ0]
      have hxy0 : 0 ≤ (z τ).2 / p.y := div_nonneg (hx τ hτ0).le hy.le
      have h3 : |(z τ).2 / p.y * (p.m * (z τ).1 / (p.a + (z τ).1) - p.D₀)| ≤
          C * (κ / (2 * (C + 1))) := by
        rw [abs_mul, abs_of_nonneg hxy0]
        exact mul_le_mul hxy h2.le (abs_nonneg _) hCpos.le
      have h4 : C * (κ / (2 * (C + 1))) < κ / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ hC2 two_pos]
        linarith
      have h5 := abs_lt.1 h1
      have h6 := abs_le.1 h3
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have hkey : ∀ τ, S' τ = ((p.γ * (z τ).1 * (1 - (z τ).1 / p.K) - p.D₀ * xs / p.y) -
        (z τ).2 / p.y * (p.m * (z τ).1 / (p.a + (z τ).1) - p.D₀)) +
          p.D₀ / p.y * (xs - (z τ).2) := fun τ => by
      simp only [hS']
      ring
    have hT : t ≤ t + δ := by linarith
    have hxvar : ∀ τ ∈ Icc t (t + δ), |(z τ).2 - (z t).2| ≤ ε / 2 := fun τ hτ => by
      have h1 := norm_sub_le_of_deriv (f := fun s => (z s).2) (f' := X') hxw hXM ht0 hτ.1
      rw [Real.norm_eq_abs] at h1
      have h2 : M₂ * (τ - t) ≤ M₂ * δ := mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hM₂pos.le
      have h3 : M₂ * δ = ε / 2 := by rw [hδ]; field_simp
      linarith
    have hS₁ := hN₃ t htN₃
    have hS₂ := hN₃ (t + δ) (htN₃.trans hT)
    rw [Real.dist_eq] at hS₁ hS₂
    have hS₁' := abs_lt.1 hS₁
    have hS₂' := abs_lt.1 hS₂
    have hDy : p.D₀ / p.y * (ε / 2) = 2 * κ := by rw [hκ]; field_simp; ring
    rcases le_or_gt 0 ((z t).2 - xs) with hsign | hsign
    · -- the predator is well above `x*`: the prey decreases by at least `κ δ`
      have hge : ε ≤ (z t).2 - xs := by rwa [abs_of_nonneg hsign] at hfar
      have hdec := le_sub_of_deriv_le (c := κ) ht0 hT hSw fun τ hτ => by
        have h1 := abs_lt.1 (hr τ hτ.1)
        have h2 := abs_le.1 (hxvar τ hτ)
        have h3 : p.D₀ / p.y * (xs - (z τ).2) ≤ p.D₀ / p.y * (-(ε / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        rw [hkey τ]
        linarith
      have : κ * (t + δ - t) = κ * δ := by ring
      linarith
    · -- the predator is well below `x*`: the prey increases by at least `κ δ`
      have hge : ε ≤ xs - (z t).2 := by
        rw [abs_of_neg hsign] at hfar; linarith
      have hinc := le_sub_of_deriv_le (f := fun s => -(z s).1) (w := fun τ => -S' τ) (c := κ) ht0
        hT (fun τ hτ => (hSw τ hτ).neg) fun τ hτ => by
          have h1 := abs_lt.1 (hr τ hτ.1)
          have h2 := abs_le.1 (hxvar τ hτ)
          have h3 : p.D₀ / p.y * (ε / 2) ≤ p.D₀ / p.y * (xs - (z τ).2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          rw [hkey τ]
          linarith
      have : κ * (t + δ - t) = κ * δ := by ring
      linarith
  have hlim : p.coexistenceEq = (p.lam, xs) := rfl
  rw [hlim]
  exact hSl.prodMk_nhds hxx

end Params

end Domains.Biology.Ecology.RosenzweigMacArthur
