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
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The Rosenzweig–MacArthur predator–prey model: predator extinction

Prey `S` with logistic growth rate `γ` and carrying capacity `K`, and predators `x` with a Holling
type II (Monod) functional response of maximal rate `m` and half-saturation constant `a`, yield `y`
and death rate `D₀`, all positive (`Params`), evolve by

  `S' = γ S (1 - S / K) - (m / y) x S / (a + S)`,   `x' = x (m S / (a + S) - D₀)`

(`Params.field`, `Params.IsSolution`). For `m > D₀`, the break-even prey density is
`λ = a / (m / D₀ - 1)` (`Params.lam`), the prey density at which the predator's per-capita growth
rate `m S / (a + S) - D₀` vanishes, and for `m > D₀` and `λ < K` the point `(λ, x*)` with
`x* = (γ y / m) (1 - λ / K) (a + λ)` is the coexistence equilibrium (`Params.coexistenceEq`).
This module proves case (i) of the global behaviour described by Cheng (1981): if `m ≤ D₀`, or
`m > D₀` and `K ≤ λ`, every solution on `[0, ∞)` with positive initial densities converges to the
predator-free equilibrium `(K, 0)`.

## Main definitions

* `Params`: the parameters `γ, K, m, a, y, D₀ > 0`.
* `Params.field`, `Params.IsSolution`: the vector field and its solutions on `[0, ∞)`.
* `Params.lam`, `Params.coexistenceEq`: the break-even prey density `λ` and the point `(λ, x*)`.

## Main results

* `Params.tendsto_preyOnly`: **case (i), predator extinction**. If `m ≤ D₀`, or `m > D₀` and
  `K ≤ λ`, every solution on `[0, ∞)` with `S(0) > 0` and `x(0) > 0` converges to `(K, 0)`.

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
`-γ a (S - K)² / (K (a + K))`. Such a solution is bounded: `S ≤ max (S(0), K)`
(`IsSolution.fst_le_max`) and `x ≤ y V(S(0), x(0))`; so `S'` is bounded, and `S → K` by
`MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation` applied to `V` and
`|S - K|`. Then `V` converges to some `L ≥ 0` and `x → y L`. If `L > 0`, then `S'` would tend to
`-m L K / (a + K) < 0` and drive `S` below `0`; so `L = 0`.

`preyOnlyLyapunov` is an undocumented part of the proof. Supporting public lemmas:
`IsSolution.hasDerivAt_fst`, `IsSolution.hasDerivAt_snd`, `IsSolution.continuousOn_fst`,
`IsSolution.continuousOn_snd`, `IsSolution.fst_pos`, `IsSolution.snd_pos`,
`IsSolution.fst_le_max`, `IsSolution.eventually_fst_le` (for positive initial densities and
`ε > 0`, eventually `S ≤ K + ε`), `IsSolution.fst_add_snd_div_le` (along every solution, the total
biomass `S + x / y` stays at most `max (S(0) + x(0) / y, K (γ + D₀)² / (4 γ D₀))`),
`div_le_preyOnlyLyapunov`, `preyOnlyLyapunov_nonneg`, `IsSolution.hasDerivAt_preyOnlyLyapunov`
and `rate_le_of_preyOnly`.

## References

* K.-S. Cheng, *Uniqueness of a limit cycle for a predator-prey system*, SIAM J. Math. Anal. 12
  (1981) 541–548, §1, <https://doi.org/10.1137/0512047>.
-/

@[expose] public section

open Filter Topology Set

namespace Domains.Biology.Ecology.RosenzweigMacArthur

/-- **Rosenzweig–MacArthur parameters.** Parameters of the Rosenzweig–MacArthur model, all
positive.

Source: K.-S. Cheng, "Uniqueness of a limit cycle for a predator-prey system", SIAM J. Math.
Anal. 12 (1981) 541–548, §1. -/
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

Cheng's version: the same field at densities `S, x ≥ 0`, where `a + S > 0`.

Source: Cheng (1981), §1. -/
noncomputable def field (z : ℝ × ℝ) : ℝ × ℝ :=
  (p.γ * z.1 * (1 - z.1 / p.K) - p.m / p.y * z.2 * z.1 / (p.a + z.1),
    z.2 * (p.m * z.1 / (p.a + z.1) - p.D₀))

/-- **Solution of the model.** `z` solves the model on `[0, ∞)`: `z'(t) = field (z t)` for every
`t ≥ 0`, the derivative at `t = 0` being two-sided, from any initial point `z(0)`.

Cheng's version: the solutions of the same system for `t ≥ 0`, at densities `S, x ≥ 0`.

Source: Cheng (1981), §1. -/
def IsSolution (z : ℝ → ℝ × ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → HasDerivAt z (p.field (z t)) t

/-- **Break-even prey density.** The break-even prey density `λ = a / (m / D₀ - 1)`, for all
parameters, with `a / 0` read as `0` when `m = D₀`.

Cheng's version: `λ = a / (b - 1)` with `b = m / D₀ > 1`.

Source: Cheng (1981), §1. -/
noncomputable def lam : ℝ := p.a / (p.m / p.D₀ - 1)

/-- **Coexistence equilibrium.** The point `(λ, x*)` with `x* = (γ y / m) (1 - λ / K) (a + λ)`, for
all parameters.

Cheng's version: the coexistence equilibrium `(λ, x*)`, for `m > D₀` and `λ < K`.

Source: Cheng (1981), §1. -/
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

Source: K.-S. Cheng, "Uniqueness of a limit cycle for a predator-prey system", SIAM J. Math.
Anal. 12 (1981) 541–548, §1. The proof, through the function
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
  -- bounds: `S ≤ B`, `x ≤ X` and `|S'| ≤ M`
  set B := max (z 0).1 p.K with hB
  set X := p.y * W 0 with hX
  set M := p.γ * B * (1 + B / p.K) + p.m / p.y * X with hM
  set S' : ℝ → ℝ := fun t => p.γ * (z t).1 * (1 - (z t).1 / p.K) -
    p.m / p.y * (z t).2 * (z t).1 / (p.a + (z t).1) with hS'
  have hSw : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => (z s).1) (S' t) (Ici 0) t := fun t ht =>
    (hz.hasDerivAt_fst ht).hasDerivWithinAt
  have hxX : ∀ t, 0 ≤ t → (z t).2 ≤ X := fun t ht => by
    have h1 : W t ≤ W 0 := hanti self_mem_Ici ht ht
    have h2 : (z t).2 / p.y ≤ W t := p.div_le_preyOnlyLyapunov (hS t ht)
    rw [div_le_iff₀ hy] at h2
    simp only [hX]
    nlinarith
  have hSM : ∀ t, 0 ≤ t → |S' t| ≤ M := fun t ht => by
    have hSt := hS t ht
    have hxt := hx t ht
    have hSB : (z t).1 ≤ B := hz.fst_le_max h₀₁ h₀₂ ht
    have hKB : p.K ≤ B := le_max_right _ _
    have hBpos : 0 < B := hK.trans_le hKB
    have hfrac : (z t).1 / (p.a + (z t).1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hpred0 : 0 ≤ p.m / p.y * (z t).2 * (z t).1 / (p.a + (z t).1) := by positivity
    have hpred : p.m / p.y * (z t).2 * (z t).1 / (p.a + (z t).1) ≤ p.m / p.y * X := by
      rw [mul_div_assoc]
      calc p.m / p.y * (z t).2 * ((z t).1 / (p.a + (z t).1)) ≤ p.m / p.y * (z t).2 * 1 :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ ≤ p.m / p.y * X := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left (hxX t ht) (by positivity)
    have hlog1 : p.γ * (z t).1 * (1 - (z t).1 / p.K) ≤ p.γ * B * (1 + B / p.K) := by
      have h1 : 1 - (z t).1 / p.K ≤ 1 + B / p.K := by
        have := div_pos hSt hK; have := div_pos hBpos hK; linarith
      calc p.γ * (z t).1 * (1 - (z t).1 / p.K) ≤ p.γ * (z t).1 * (1 + B / p.K) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ p.γ * B * (1 + B / p.K) := by
            have := div_pos hBpos hK
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSB hγ.le) (by positivity)
    have hlog2 : -(p.γ * B * (1 + B / p.K)) ≤ p.γ * (z t).1 * (1 - (z t).1 / p.K) := by
      have heq : p.γ * (z t).1 * (1 - (z t).1 / p.K) =
          p.γ * (z t).1 - p.γ * ((z t).1 * (z t).1) / p.K := by ring
      have heqB : p.γ * B * (1 + B / p.K) = p.γ * B + p.γ * (B * B) / p.K := by ring
      rw [heq, heqB]
      have h1 : p.γ * ((z t).1 * (z t).1) / p.K ≤ p.γ * (B * B) / p.K :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul hSB hSB hSt.le hBpos.le) hγ.le) hK.le
      have h2 : 0 ≤ p.γ * (z t).1 := by positivity
      have h3 : 0 ≤ p.γ * B := by positivity
      linarith
    rw [abs_le]
    constructor <;> simp only [hS', hM] <;> linarith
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

end Params

end Domains.Biology.Ecology.RosenzweigMacArthur
