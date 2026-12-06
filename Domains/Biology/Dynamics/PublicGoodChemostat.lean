/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FinCases
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Analysis.ODE.GatedOrthantInvariance
import MathlibExt.Analysis.ODE.ScalarLinearPositivity

/-!
# Tragedy of the commons in the public-good chemostat

In a chemostat with dilution rate `D(t)` and inflow concentration `S⁰(t)` of an unprocessed
nutrient `S`, an extracellular enzyme `E` converts `S` into a processed nutrient `P` at rate
`G(E, S)`. A cooperator `X₁` and an obligate cheater `X₂` take up `P` at the per capita rate
`F(P) / γ`, with yield `γ`; the cooperator puts the fraction `q` of its uptake into growth and
`1 - q` into enzyme, and the cheater makes no enzyme:

  `S' = D(t) (S⁰(t) - S) - G(E, S)`,
  `P' = G(E, S) - (X₁ + X₂) F(P) / γ - D(t) P`,
  `E' = (1 - q) X₁ F(P) - D(t) E`,
  `X₁' = X₁ (q F(P) - D(t))`,   `X₂' = X₂ (F(P) - D(t))`.

A state is a point `x : Fin 5 → ℝ` with `x 0 = S`, `x 1 = P`, `x 2 = E`, `x 3 = X₁` and
`x 4 = X₂`, and a solution on `[0, ∞)` is an integral curve
`IsIntegralCurveOn x (field G F q γ D S₀) (Ici 0)`, with derivatives within `[0, ∞)`.

Let `G` and `F` be continuously differentiable with `G ≥ 0` on the closed quadrant,
`G(0, S) = G(E, 0) = 0`, `F ≥ 0` on `[0, ∞)` and `F(0) = 0`, let `0 < q < 1` and `γ > 0`, and
let `D` lie between two positive bounds and `S⁰` between `0` and a bound. Then every solution
with a nonnegative initial state stays nonnegative, and if the cheater is present initially,
`X₂(0) > 0`, then `P`, `E`, `X₁` and `X₂` tend to `0` (`tendsto_zero_of_cheater_pos`). The same
holds when the enzyme acts through an intermediate complex `C`, `S + E ⇌ C → P + E`, with
mass-action rates (`complexField`), where `C` tends to `0` as well
(`complex_tendsto_zero_of_cheater_pos`).

## Proof

On each face of the closed orthant the field points into it, and the field is Lipschitz on
bounded sets, so the orthant is forward invariant. The total mass
`m = S + P + (E + X₁ + X₂) / γ` satisfies `m' = D(t) (S⁰(t) - m)`, which bounds the solution.
Following the first proof of Schuster, Foxall, Finch, Smith and De Leenheer (S1 Appendix),
`u = X₁ X₂^{-q}` satisfies `u' = -(1 - q) D(t) u`, so `X₁ = u X₂^q → 0`, and
`z = ((1 - q) / q) X₁ - E` satisfies `z' = -D(t) z`, so `E → 0`. As `G` is uniformly continuous
on compact sets and vanishes at `E = 0`, `G(E, S) → 0`, and `P' ≤ G(E, S) - D(t) P` gives
`P → 0`. Then `F(P) → 0`, and `X₂' ≤ -(D_min / 2) X₂` eventually gives `X₂ → 0`. With the
complex, `E + C` satisfies the equation of `E` (S2 Appendix), and `k_cat C` takes the place of
`G(E, S)`.

## References

* M. Schuster, E. Foxall, D. Finch, H. Smith and P. De Leenheer, "Tragedy of the commons in the
  chemostat", PLoS ONE 12 (2017) e0186119: Results, Eqs. (1)–(11), hypotheses H1 and H2 and
  Theorem 1; S1 Appendix, "Proof of Theorem 1"; S2 Appendix, "More general digestion networks".
-/

@[expose] public section

open Filter Set Real
open scoped Topology NNReal

namespace Domains.Biology.Dynamics.PublicGoodChemostat

open MathlibExt.Analysis.ODE (preserves_nonnegative_of_lipschitzOnWith_of_inward)
open MathlibExt.Analysis.ODE.ComparisonBounds (le_of_decay abs_le_of_decay)
open MathlibExt.Analysis.ODE.ScalarLinearPositivity (pos_of_neg_mul_le_hasDerivWithinAt)

/-- **The public-good chemostat.** The right-hand side, at time `t` and state `x : Fin 5 → ℝ`
with unprocessed nutrient `S = x 0`, processed nutrient `P = x 1`, enzyme `E = x 2`, cooperator
`X₁ = x 3` and cheater `X₂ = x 4`, of

  `S' = D(t) (S⁰(t) - S) - G(E, S)`,
  `P' = G(E, S) - (X₁ + X₂) F(P) / γ - D(t) P`,
  `E' = (1 - q) X₁ F(P) - D(t) E`,
  `X₁' = X₁ (q F(P) - D(t))`,   `X₂' = X₂ (F(P) - D(t))`,

with dilution rate `D`, inflow concentration `S⁰ = S₀` of unprocessed nutrient, processing rate
`G`, per capita uptake rate `F(P) / γ` of processed nutrient, yield `γ` and fraction `q` of the
cooperator's uptake put into growth (a quotient by `0` is `0`). -/
noncomputable def field (G : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (q γ : ℝ) (D S₀ : ℝ → ℝ) (t : ℝ)
    (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![D t * (S₀ t - x 0) - G (x 2) (x 0),
    G (x 2) (x 0) - (x 3 + x 4) * F (x 1) / γ - D t * x 1,
    (1 - q) * x 3 * F (x 1) - D t * x 2,
    x 3 * (q * F (x 1) - D t),
    x 4 * (F (x 1) - D t)]

/-- **The public-good chemostat with an enzyme–substrate complex.** The right-hand side, at time
`t` and state `y : Fin 6 → ℝ` with unprocessed nutrient `s = y 0`, processed nutrient `p = y 1`,
free enzyme `e = y 2`, complex `c = y 3`, cooperator `x₁ = y 4` and cheater `x₂ = y 5`, of

  `s' = D(t) (S⁰(t) - s) - k_on e s + k_off c`,
  `p' = k_cat c - (x₁ + x₂) f(p) - D(t) p`,
  `e' = (1 - q) x₁ f(p) - k_on e s + k_off c + k_cat c - D(t) e`,
  `c' = k_on e s - k_off c - k_cat c - D(t) c`,
  `x₁' = x₁ (q f(p) - D(t))`,   `x₂' = x₂ (f(p) - D(t))`:

the reactions `S + E ⇌ C → P + E`, with mass-action rate constants `k_on = kOn` and
`k_off = kOff` for the first and `k_cat = kCat` for the second, in the scaled variables of
Schuster, Foxall, Finch, Smith and De Leenheer, whose Eqs. (6)–(11) write `k₁`, `k₋₁` and `k₂`
for them. -/
noncomputable def complexField (f : ℝ → ℝ) (q kOn kOff kCat : ℝ) (D S₀ : ℝ → ℝ) (t : ℝ)
    (y : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![D t * (S₀ t - y 0) - kOn * y 2 * y 0 + kOff * y 3,
    kCat * y 3 - (y 4 + y 5) * f (y 1) - D t * y 1,
    (1 - q) * y 4 * f (y 1) - kOn * y 2 * y 0 + kOff * y 3 + kCat * y 3 - D t * y 2,
    kOn * y 2 * y 0 - kOff * y 3 - kCat * y 3 - D t * y 3,
    y 4 * (q * f (y 1) - D t),
    y 5 * (f (y 1) - D t)]

/-! ### Scalar decay estimates -/

private theorem tendsto_const_mul_exp {C lam T : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t => C * exp (-lam * (t - T))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => lam * (t - T)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop hlam |>.congr
      fun t => by simp [sub_eq_add_neg]
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
  simpa [Function.comp_def, neg_mul] using h2

private theorem le_of_decay_from {w a g : ℝ → ℝ} {lam G T : ℝ} (hlam : 0 < lam) (hG : 0 ≤ G)
    (hw : ∀ t, T ≤ t → HasDerivAt w (-a t * w t + g t) t) (ha : ∀ t, T ≤ t → lam ≤ a t)
    (hg : ∀ t, T ≤ t → g t ≤ G) {t : ℝ} (ht : T ≤ t) :
    w t ≤ |w T| * exp (-lam * (t - T)) + G / lam := by
  have h := le_of_decay (w := fun s => w (T + s)) (a := fun s => a (T + s))
    (g := fun s => g (T + s)) hlam hG
    (fun s hs => by simpa using (hw (T + s) (by linarith)).comp_const_add T s)
    (fun s hs => ha _ (by linarith)) (fun s hs => hg _ (by linarith)) (sub_nonneg.2 ht)
  simpa using h

private theorem tendsto_zero_of_decay {w a : ℝ → ℝ} {lam T : ℝ} (hlam : 0 < lam)
    (hw : ∀ t, T ≤ t → HasDerivAt w (-a t * w t) t) (ha : ∀ t, T ≤ t → lam ≤ a t) :
    Tendsto w atTop (𝓝 0) := by
  have hb : ∀ t, T ≤ t → |w t| ≤ |w T| * exp (-lam * (t - T)) := by
    intro t ht
    have h := abs_le_of_decay (w := fun s => w (T + s)) (a := fun s => a (T + s))
      (g := fun _ => 0) (G := 0) hlam
      (fun s hs => by simpa using (hw (T + s) (by linarith)).comp_const_add T s)
      (fun s hs => ha _ (by linarith)) (fun s _ => by simp) (sub_nonneg.2 ht)
    simpa using h
  exact squeeze_zero_norm' (eventually_atTop.2 ⟨T, fun t ht => by
    rw [Real.norm_eq_abs]; exact hb t ht⟩) (tendsto_const_mul_exp hlam)

/-- The convergence argument, for the scalar coordinates of a nonnegative bounded solution:
`X₁` and `X₂` as the cooperator and the cheater, `W` with the equation of the enzyme, and `P` with
`P' = -D P + g`, where `g ≤ H` and `H` becomes small once `W` tends to `0`. -/
private theorem core {F : ℝ → ℝ} {q Dmin B : ℝ} {D X₁ X₂ W P g H : ℝ → ℝ}
    (hF : ContinuousAt F 0) (hF_zero : F 0 = 0) (hq₀ : 0 < q) (hq₁ : q < 1) (hDmin : 0 < Dmin)
    (hD : ∀ t, 0 ≤ t → Dmin ≤ D t)
    (hX₁ : ∀ t, 0 ≤ t → 0 ≤ X₁ t) (hX₂ : ∀ t, 0 ≤ t → 0 < X₂ t) (hP : ∀ t, 0 ≤ t → 0 ≤ P t)
    (hB : ∀ t, 1 ≤ t → X₂ t ≤ B)
    (dX₁ : ∀ t, 0 < t → HasDerivAt X₁ (X₁ t * (q * F (P t) - D t)) t)
    (dX₂ : ∀ t, 0 < t → HasDerivAt X₂ (X₂ t * (F (P t) - D t)) t)
    (dW : ∀ t, 0 < t → HasDerivAt W ((1 - q) * X₁ t * F (P t) - D t * W t) t)
    (dP : ∀ t, 0 < t → HasDerivAt P (-D t * P t + g t) t) (hg : ∀ t, 0 ≤ t → g t ≤ H t)
    (hH : Tendsto W atTop (𝓝 0) → ∀ ε > 0, ∀ᶠ t in atTop, H t ≤ ε) :
    Tendsto X₁ atTop (𝓝 0) ∧ Tendsto W atTop (𝓝 0) ∧ Tendsto P atTop (𝓝 0) ∧
      Tendsto X₂ atTop (𝓝 0) := by
  -- `u = X₁ X₂^{-q}` decays at rate `(1 - q) D_min`.
  let u : ℝ → ℝ := fun t => X₁ t * X₂ t ^ (-q)
  have hu : Tendsto u atTop (𝓝 0) := by
    refine tendsto_zero_of_decay (a := fun t => (1 - q) * D t) (T := 1)
      (mul_pos (sub_pos.2 hq₁) hDmin) (fun t ht => ?_)
      (fun t ht => mul_le_mul_of_nonneg_left (hD t (by linarith)) (sub_pos.2 hq₁).le)
    have ht0 : 0 < t := by linarith
    have hne : X₂ t ≠ 0 := (hX₂ t ht0.le).ne'
    refine ((dX₁ t ht0).mul ((dX₂ t ht0).rpow_const (p := -q) (Or.inl hne))).congr_deriv ?_
    rw [Real.rpow_sub_one hne]
    field_simp
    ring
  have hX₁lim : Tendsto X₁ atTop (𝓝 0) := by
    have hBq : Tendsto (fun t => u t * B ^ q) atTop (𝓝 0) := by
      simpa using hu.mul_const (B ^ q)
    refine squeeze_zero' (eventually_atTop.2 ⟨0, fun t ht => hX₁ t ht⟩)
      (eventually_atTop.2 ⟨1, fun t ht => ?_⟩) hBq
    have hpos := hX₂ t (by linarith)
    have hX : X₁ t = u t * X₂ t ^ q := by
      simp only [u, mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hX]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le (hB t ht) hq₀.le)
      (mul_nonneg (hX₁ t (by linarith)) (Real.rpow_nonneg hpos.le _))
  -- `z = ((1 - q) / q) X₁ - W` decays at rate `D_min`.
  have hz : Tendsto (fun t => (1 - q) / q * X₁ t - W t) atTop (𝓝 0) := by
    refine tendsto_zero_of_decay (a := D) (T := 1) hDmin (fun t ht => ?_)
      (fun t ht => hD t (by linarith))
    have ht0 : 0 < t := by linarith
    refine (((dX₁ t ht0).const_mul ((1 - q) / q)).sub (dW t ht0)).congr_deriv ?_
    field_simp
    ring
  have hWlim : Tendsto W atTop (𝓝 0) := by
    have h := (hX₁lim.const_mul ((1 - q) / q)).sub hz
    simpa using h
  -- `P' ≤ H - D_min P` with `H` eventually small.
  have hPlim : Tendsto P atTop (𝓝 0) := by
    have hsmall : ∀ ε > 0, ∀ᶠ t in atTop, P t ≤ ε := by
      intro ε hε
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hH hWlim (ε * Dmin / 2) (by positivity))
      set T := max T₁ 1 with hTdef
      have hT1 : 1 ≤ T := le_max_right _ _
      have hbound : ∀ t, T ≤ t → P t ≤ |P T| * exp (-Dmin * (t - T)) + ε * Dmin / 2 / Dmin :=
        fun t ht => le_of_decay_from hDmin (by positivity)
          (fun s hs => dP s (by linarith)) (fun s hs => hD s (by linarith))
          (fun s hs => (hg s (by linarith)).trans (hT₁ s ((le_max_left _ _).trans hs))) ht
      filter_upwards [eventually_ge_atTop T,
        (tendsto_const_mul_exp (C := |P T|) (T := T) hDmin).eventually
          (ge_mem_nhds (half_pos hε))] with t ht hexp
      have h := hbound t ht
      have hcancel : ε * Dmin / 2 / Dmin = ε / 2 := by field_simp
      linarith
    exact tendsto_order.2 ⟨fun b hb => eventually_atTop.2 ⟨0, fun t ht => hb.trans_le (hP t ht)⟩,
      fun b hb => (hsmall (b / 2) (half_pos hb)).mono fun t ht => by linarith⟩
  -- Once `F(P) ≤ D_min / 2`, the cheater decays at rate `D_min / 2`.
  have hX₂lim : Tendsto X₂ atTop (𝓝 0) := by
    have hFP : Tendsto (fun t => F (P t)) atTop (𝓝 0) := by
      have h := hF.tendsto.comp hPlim
      rw [hF_zero] at h
      exact h
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hFP.eventually (ge_mem_nhds (half_pos hDmin)))
    refine tendsto_zero_of_decay (a := fun t => D t - F (P t)) (T := max T₁ 1)
      (half_pos hDmin) (fun t ht => ?_) (fun t ht => ?_)
    · have ht0 : 0 < t := by linarith [le_max_right T₁ 1]
      exact (dX₂ t ht0).congr_deriv (by ring)
    · have := hT₁ t ((le_max_left _ _).trans ht)
      have := hD t (by linarith [le_max_right T₁ 1])
      linarith
  exact ⟨hX₁lim, hWlim, hPlim, hX₂lim⟩

/-! ### Forward invariance of the orthant -/

/-- A field `N y + D(t) (c(t) - y)` with `N` continuously differentiable and `0 ≤ D ≤ D_max` on
`[0, ∞)` is Lipschitz on each closed ball, with one constant for all times. -/
private theorem lipschitzOnWith_split {n : ℕ} {N : (Fin n → ℝ) → Fin n → ℝ}
    (hN : ContDiff ℝ 1 N) {D : ℝ → ℝ} {c : ℝ → Fin n → ℝ} {Dmax : ℝ}
    (hD : ∀ t, 0 ≤ t → 0 ≤ D t ∧ D t ≤ Dmax) :
    ∀ s ∈ Ici (0 : ℝ), ∀ u ∈ Ici (0 : ℝ), s ≤ u → ∀ R : ℝ, ∃ L, ∀ t ∈ Icc s u,
      LipschitzOnWith L (fun y => N y + D t • (c t - y)) (Metric.closedBall 0 R) := by
  intro s hs u _ _ R
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Fin n → ℝ) R) hN.locallyLipschitz.locallyLipschitzOn
  refine ⟨L + Real.toNNReal Dmax, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (mem_Ici.1 hs).trans ht.1
  have hA : LipschitzWith (Real.toNNReal Dmax) fun y : Fin n → ℝ => D t • (c t - y) := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hD t ht0).1, show c t - y - (c t - z) = z - y by abel, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right ((hD t ht0).2.trans (Real.le_coe_toNNReal Dmax))
      (norm_nonneg _)
  exact hL.add hA.lipschitzOnWith

/-! ### The public-good chemostat -/

section Field

variable {G : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {q γ : ℝ} {D S₀ : ℝ → ℝ} {t : ℝ} {x : Fin 5 → ℝ}

@[simp] theorem field_apply_zero : field G F q γ D S₀ t x 0 = D t * (S₀ t - x 0) - G (x 2) (x 0) :=
  rfl

@[simp] theorem field_apply_one :
    field G F q γ D S₀ t x 1 = G (x 2) (x 0) - (x 3 + x 4) * F (x 1) / γ - D t * x 1 := rfl

@[simp] theorem field_apply_two :
    field G F q γ D S₀ t x 2 = (1 - q) * x 3 * F (x 1) - D t * x 2 := rfl

@[simp] theorem field_apply_three : field G F q γ D S₀ t x 3 = x 3 * (q * F (x 1) - D t) := rfl

@[simp] theorem field_apply_four : field G F q γ D S₀ t x 4 = x 4 * (F (x 1) - D t) := rfl

/-- The part of `field` that does not involve the operating conditions. -/
private noncomputable def reaction (G : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (q γ : ℝ) (x : Fin 5 → ℝ) :
    Fin 5 → ℝ :=
  ![-G (x 2) (x 0), G (x 2) (x 0) - (x 3 + x 4) * F (x 1) / γ, (1 - q) * x 3 * F (x 1),
    q * x 3 * F (x 1), x 4 * F (x 1)]

private theorem field_eq_reaction :
    field G F q γ D S₀ t = fun x => reaction G F q γ x + D t • (S₀ t • Pi.single 0 1 - x) := by
  funext x i
  fin_cases i <;> simp [field, reaction] <;> ring

private theorem contDiff_reaction (hG : ContDiff ℝ 1 (Function.uncurry G)) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (reaction G F q γ) := by
  have hpair : ContDiff ℝ 1 fun x : Fin 5 → ℝ => ((x 2, x 0) : ℝ × ℝ) := by fun_prop
  have hG' : ContDiff ℝ 1 fun x : Fin 5 → ℝ => G (x 2) (x 0) := hG.comp hpair
  have h1 : ContDiff ℝ 1 fun x : Fin 5 → ℝ => x 1 := by fun_prop
  have hF' : ContDiff ℝ 1 fun x : Fin 5 → ℝ => F (x 1) := hF.comp h1
  have h3 : ContDiff ℝ 1 fun x : Fin 5 → ℝ => x 3 := by fun_prop
  have h4 : ContDiff ℝ 1 fun x : Fin 5 → ℝ => x 4 := by fun_prop
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact hG'.neg
  · exact hG'.sub (((h3.add h4).mul hF').div_const γ)
  · exact (contDiff_const.mul h3).mul hF'
  · exact (contDiff_const.mul h3).mul hF'
  · exact h4.mul hF'

private theorem field_inward (hG_nonneg : ∀ E S, 0 ≤ E → 0 ≤ S → 0 ≤ G E S)
    (hG_substrate : ∀ E, 0 ≤ E → G E 0 = 0) (hF_nonneg : ∀ P, 0 ≤ P → 0 ≤ F P)
    (hF_zero : F 0 = 0) (hq₁ : q < 1) (hDt : 0 ≤ D t) (hSt : 0 ≤ S₀ t) (y : Fin 5 → ℝ)
    (hy : ∀ j, 0 ≤ y j) (i : Fin 5) (hi : y i = 0) : 0 ≤ field G F q γ D S₀ t y i := by
  fin_cases i
  · change y 0 = 0 at hi
    change 0 ≤ D t * (S₀ t - y 0) - G (y 2) (y 0)
    rw [hi, hG_substrate _ (hy 2), sub_zero, sub_zero]
    exact mul_nonneg hDt hSt
  · change y 1 = 0 at hi
    change 0 ≤ G (y 2) (y 0) - (y 3 + y 4) * F (y 1) / γ - D t * y 1
    rw [hi, hF_zero, mul_zero, zero_div, sub_zero, mul_zero, sub_zero]
    exact hG_nonneg _ _ (hy 2) (hy 0)
  · change y 2 = 0 at hi
    change 0 ≤ (1 - q) * y 3 * F (y 1) - D t * y 2
    rw [hi, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg (sub_pos.2 hq₁).le (hy 3)) (hF_nonneg _ (hy 1))
  · change y 3 = 0 at hi
    change 0 ≤ y 3 * (q * F (y 1) - D t)
    rw [hi, zero_mul]
  · change y 4 = 0 at hi
    change 0 ≤ y 4 * (F (y 1) - D t)
    rw [hi, zero_mul]

end Field

/-- **Obligate cheaters drive the public-good chemostat to washout.** Let `G : ℝ → ℝ → ℝ` and
`F : ℝ → ℝ` be continuously differentiable, with `G(E, S) ≥ 0` for `E, S ≥ 0`, `G(0, S) = 0` for
`S ≥ 0`, `G(E, 0) = 0` for `E ≥ 0`, `F(P) ≥ 0` for `P ≥ 0` and `F(0) = 0`. Let `0 < q < 1` and
`γ > 0`, and let the dilution rate `D` and the inflow concentration `S₀` satisfy
`0 < D_min ≤ D(t) ≤ D_max` and `0 ≤ S₀(t) ≤ S_max` for `t ≥ 0`. Let `x` be a solution on
`[0, ∞)` of the public-good chemostat `field G F q γ D S₀`, with derivatives within `[0, ∞)`,
whose initial state is nonnegative with a cheater present, `X₂(0) = x 0 4 > 0`. Then `x t` is
nonnegative for every `t ≥ 0`, and every coordinate other than the unprocessed nutrient, that is
`P`, `E`, `X₁` and `X₂`, tends to `0` as `t → ∞`.

Schuster, Foxall, Finch, Smith and De Leenheer's version (Results, hypotheses H1 and H2 and
Theorem 1): `G : ℝ₊ × ℝ₊ → ℝ₊` and `F : ℝ₊ → ℝ₊` are `C¹`, with `G(0, S) = G(E, 0) = 0` for all
`E, S ≥ 0` and `F(0) = 0`; `D` and `S⁰` are continuous on `[0, ∞)` and lie between positive lower
and upper bounds; if `X₂(0) > 0`, then `(P, E, X₁, X₂) → (0, 0, 0, 0)` as `t → ∞`.

Source: M. Schuster, E. Foxall, D. Finch, H. Smith and P. De Leenheer, "Tragedy of the commons in
the chemostat", PLoS ONE 12 (2017) e0186119, Results, Eqs. (1)–(5), H1, H2 and Theorem 1, and
S1 Appendix. -/
theorem tendsto_zero_of_cheater_pos {G : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {q γ Dmin Dmax Smax : ℝ}
    {D S₀ : ℝ → ℝ} (hG : ContDiff ℝ 1 (Function.uncurry G)) (hF : ContDiff ℝ 1 F)
    (hG_nonneg : ∀ E S, 0 ≤ E → 0 ≤ S → 0 ≤ G E S) (hG_enzyme : ∀ S, 0 ≤ S → G 0 S = 0)
    (hG_substrate : ∀ E, 0 ≤ E → G E 0 = 0) (hF_nonneg : ∀ P, 0 ≤ P → 0 ≤ F P)
    (hF_zero : F 0 = 0) (hq₀ : 0 < q) (hq₁ : q < 1) (hγ : 0 < γ) (hDmin : 0 < Dmin)
    (hD : ∀ t, 0 ≤ t → Dmin ≤ D t ∧ D t ≤ Dmax) (hS₀ : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ S₀ t ≤ Smax)
    {x : ℝ → Fin 5 → ℝ} (hx : IsIntegralCurveOn x (field G F q γ D S₀) (Ici 0))
    (hx₀ : ∀ i, 0 ≤ x 0 i) (hcheater : 0 < x 0 4) :
    (∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) ∧ ∀ i, i ≠ 0 → Tendsto (fun t => x t i) atTop (𝓝 0) := by
  have hD' : ∀ t, 0 ≤ t → 0 ≤ D t ∧ D t ≤ Dmax := fun t ht =>
    ⟨hDmin.le.trans (hD t ht).1, (hD t ht).2⟩
  have hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i := by
    intro t ht
    refine preserves_nonnegative_of_lipschitzOnWith_of_inward ordConnected_Ici
      (fun s hs u hu hsu R => ?_) (fun s hs y hy i hi => field_inward hG_nonneg hG_substrate
        hF_nonneg hF_zero hq₁ (hD' s hs).1 (hS₀ s hs).1 y hy i hi) hx (mem_Ici.2 le_rfl) hx₀ t ht ht
    obtain ⟨L, hL⟩ := lipschitzOnWith_split (contDiff_reaction (q := q) (γ := γ) hG hF)
      (c := fun t => S₀ t • Pi.single 0 1) hD' s hs u hu hsu R
    exact ⟨L, fun t ht => by rw [field_eq_reaction]; exact hL t ht⟩
  have hderiv : ∀ t, 0 < t → ∀ i,
      HasDerivAt (fun s => x s i) (field G F q γ D S₀ t (x t) i) t :=
    fun t ht i => hasDerivAt_pi.1 ((hx t ht.le).hasDerivAt (Ici_mem_nhds ht)) i
  -- The total mass bounds the solution.
  let m : ℝ → ℝ := fun t => x t 0 + x t 1 + (x t 2 + x t 3 + x t 4) / γ
  set M := |m 1| + Dmax * Smax / Dmin with hMdef
  have hm : ∀ t, 1 ≤ t → m t ≤ M := by
    intro t ht
    have hDmax : 0 ≤ Dmax := (hD' 0 le_rfl).1.trans (hD' 0 le_rfl).2
    have hGm : 0 ≤ Dmax * Smax := mul_nonneg hDmax ((hS₀ 0 le_rfl).1.trans (hS₀ 0 le_rfl).2)
    have h := le_of_decay_from (w := m) (a := D) (g := fun t => D t * S₀ t) (T := 1) hDmin hGm
      (fun s hs => by
        have hs0 : 0 < s := by linarith
        refine (((hderiv s hs0 0).add (hderiv s hs0 1)).add ((((hderiv s hs0 2).add
          (hderiv s hs0 3)).add (hderiv s hs0 4)).div_const γ)).congr_deriv ?_
        simp only [field_apply_zero, field_apply_one, field_apply_two, field_apply_three,
          field_apply_four, m]
        field_simp
        ring)
      (fun s hs => (hD s (by linarith)).1)
      (fun s hs => mul_le_mul (hD' s (by linarith)).2 (hS₀ s (by linarith)).2
        (hS₀ s (by linarith)).1 hDmax) ht
    have hexp : exp (-Dmin * (t - 1)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    nlinarith [abs_nonneg (m 1)]
  have hS_le : ∀ t, 1 ≤ t → x t 0 ≤ M := fun t ht => by
    have hmt := hm t ht
    have ht0 : 0 ≤ t := by linarith
    have h1 := hnn t ht0 1
    have h2 := hnn t ht0 2
    have h3 := hnn t ht0 3
    have h4 := hnn t ht0 4
    have h234 : 0 ≤ (x t 2 + x t 3 + x t 4) / γ := div_nonneg (by linarith) hγ.le
    simp only [m] at hmt
    linarith
  have hX₂_le : ∀ t, 1 ≤ t → x t 4 ≤ γ * M := fun t ht => by
    have hmt := hm t ht
    have ht0 : 0 ≤ t := by linarith
    have h0 := hnn t ht0 0
    have h1 := hnn t ht0 1
    have h2 := hnn t ht0 2
    have h3 := hnn t ht0 3
    have h23 : 0 ≤ (x t 2 + x t 3) / γ := div_nonneg (by linarith) hγ.le
    have hsplit : (x t 2 + x t 3 + x t 4) / γ = (x t 2 + x t 3) / γ + x t 4 / γ := by ring
    simp only [m, hsplit] at hmt
    have h4 : x t 4 / γ ≤ M := by linarith
    rwa [div_le_iff₀ hγ, mul_comm] at h4
  have hX₂pos : ∀ t, 0 ≤ t → 0 < x t 4 := fun t ht =>
    pos_of_neg_mul_le_hasDerivWithinAt (u := fun s => x s 4)
      (u' := fun s => field G F q γ D S₀ s (x s) 4) (k := Dmax)
      (fun s hs => hasDerivWithinAt_pi.1 (hx s hs) 4)
      (fun s hs => by
        simp only [field_apply_four]
        nlinarith [hnn s hs 4, hF_nonneg _ (hnn s hs 1), (hD' s hs).2]) hcheater ht
  -- The processing rate tends to `0` with the enzyme.
  have hH : Tendsto (fun t => x t 2) atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ t in atTop, G (x t 2) (x t 0) ≤ ε := by
    intro hE ε hε
    have huc := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) M)).uniformContinuousOn_of_continuous
        hG.continuous.continuousOn
    obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hE.eventually (gt_mem_nhds (lt_min hδ one_pos))] with t ht hEt
    have hE0 := hnn t (by linarith) 2
    have hS0 := hnn t (by linarith) 0
    have hEt' := lt_min_iff.1 hEt
    have h := hδε (x t 2, x t 0) ⟨⟨hE0, hEt'.2.le⟩, ⟨hS0, hS_le t ht⟩⟩ (0, x t 0)
      ⟨⟨le_rfl, zero_le_one⟩, ⟨hS0, hS_le t ht⟩⟩ (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero,
          abs_of_nonneg hE0]
        exact max_lt hEt'.1 hδ)
    rw [Real.dist_eq] at h
    simp only [Function.uncurry_apply_pair, hG_enzyme _ hS0, sub_zero] at h
    exact (le_abs_self _).trans h.le
  obtain ⟨h₁, h₂, h₃, h₄⟩ := core (F := F) (D := D) (X₁ := fun t => x t 3)
    (X₂ := fun t => x t 4) (W := fun t => x t 2) (P := fun t => x t 1)
    (g := fun t => G (x t 2) (x t 0) - (x t 3 + x t 4) * F (x t 1) / γ)
    (H := fun t => G (x t 2) (x t 0)) (B := γ * M)
    hF.continuous.continuousAt hF_zero hq₀ hq₁ hDmin (fun t ht => (hD t ht).1)
    (fun t ht => hnn t ht 3) hX₂pos (fun t ht => hnn t ht 1) hX₂_le
    (fun t ht => hderiv t ht 3) (fun t ht => hderiv t ht 4) (fun t ht => hderiv t ht 2)
    (fun t ht => (hderiv t ht 1).congr_deriv (by simp only [field_apply_one]; ring))
    (fun t ht => by
      have := div_nonneg (mul_nonneg (add_nonneg (hnn t ht 3) (hnn t ht 4))
        (hF_nonneg _ (hnn t ht 1))) hγ.le
      linarith)
    hH
  refine ⟨hnn, fun i hi => ?_⟩
  fin_cases i
  · exact absurd rfl hi
  · exact h₃
  · exact h₂
  · exact h₁
  · exact h₄

/-! ### The chemostat with an enzyme–substrate complex -/

section ComplexField

variable {f : ℝ → ℝ} {q kOn kOff kCat : ℝ} {D S₀ : ℝ → ℝ} {t : ℝ} {y : Fin 6 → ℝ}

@[simp] theorem complexField_apply_zero : complexField f q kOn kOff kCat D S₀ t y 0 =
    D t * (S₀ t - y 0) - kOn * y 2 * y 0 + kOff * y 3 := rfl

@[simp] theorem complexField_apply_one : complexField f q kOn kOff kCat D S₀ t y 1 =
    kCat * y 3 - (y 4 + y 5) * f (y 1) - D t * y 1 := rfl

@[simp] theorem complexField_apply_two : complexField f q kOn kOff kCat D S₀ t y 2 =
    (1 - q) * y 4 * f (y 1) - kOn * y 2 * y 0 + kOff * y 3 + kCat * y 3 - D t * y 2 := rfl

@[simp] theorem complexField_apply_three : complexField f q kOn kOff kCat D S₀ t y 3 =
    kOn * y 2 * y 0 - kOff * y 3 - kCat * y 3 - D t * y 3 := rfl

@[simp] theorem complexField_apply_four : complexField f q kOn kOff kCat D S₀ t y 4 =
    y 4 * (q * f (y 1) - D t) := rfl

@[simp] theorem complexField_apply_five : complexField f q kOn kOff kCat D S₀ t y 5 =
    y 5 * (f (y 1) - D t) := rfl

/-- The part of `complexField` that does not involve the operating conditions. -/
private noncomputable def complexReaction (f : ℝ → ℝ) (q kOn kOff kCat : ℝ) (y : Fin 6 → ℝ) :
    Fin 6 → ℝ :=
  ![-(kOn * y 2 * y 0) + kOff * y 3, kCat * y 3 - (y 4 + y 5) * f (y 1),
    (1 - q) * y 4 * f (y 1) - kOn * y 2 * y 0 + kOff * y 3 + kCat * y 3,
    kOn * y 2 * y 0 - kOff * y 3 - kCat * y 3, q * y 4 * f (y 1), y 5 * f (y 1)]

private theorem complexField_eq_reaction : complexField f q kOn kOff kCat D S₀ t =
    fun y => complexReaction f q kOn kOff kCat y + D t • (S₀ t • Pi.single 0 1 - y) := by
  funext y i
  fin_cases i <;> simp [complexField, complexReaction] <;> ring

private theorem contDiff_complexReaction (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (complexReaction f q kOn kOff kCat) := by
  have h1 : ContDiff ℝ 1 fun y : Fin 6 → ℝ => y 1 := by fun_prop
  have hf' : ContDiff ℝ 1 fun y : Fin 6 → ℝ => f (y 1) := hf.comp h1
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ 1 fun y : Fin 6 → ℝ => -(kOn * y 2 * y 0) + kOff * y 3
    fun_prop
  · change ContDiff ℝ 1 fun y : Fin 6 → ℝ => kCat * y 3 - (y 4 + y 5) * f (y 1)
    fun_prop
  · change ContDiff ℝ 1 fun y : Fin 6 → ℝ =>
      (1 - q) * y 4 * f (y 1) - kOn * y 2 * y 0 + kOff * y 3 + kCat * y 3
    fun_prop
  · change ContDiff ℝ 1 fun y : Fin 6 → ℝ => kOn * y 2 * y 0 - kOff * y 3 - kCat * y 3
    fun_prop
  · change ContDiff ℝ 1 fun y : Fin 6 → ℝ => q * y 4 * f (y 1)
    fun_prop
  · change ContDiff ℝ 1 fun y : Fin 6 → ℝ => y 5 * f (y 1)
    fun_prop

private theorem complexField_inward (hf_nonneg : ∀ p, 0 ≤ p → 0 ≤ f p) (hf_zero : f 0 = 0)
    (hq₁ : q < 1) (hkOn : 0 ≤ kOn) (hkOff : 0 ≤ kOff) (hkCat : 0 ≤ kCat) (hDt : 0 ≤ D t)
    (hSt : 0 ≤ S₀ t) (z : Fin 6 → ℝ) (hz : ∀ j, 0 ≤ z j) (i : Fin 6) (hi : z i = 0) :
    0 ≤ complexField f q kOn kOff kCat D S₀ t z i := by
  fin_cases i
  · change z 0 = 0 at hi
    change 0 ≤ D t * (S₀ t - z 0) - kOn * z 2 * z 0 + kOff * z 3
    rw [hi, sub_zero, mul_zero, sub_zero]
    exact add_nonneg (mul_nonneg hDt hSt) (mul_nonneg hkOff (hz 3))
  · change z 1 = 0 at hi
    change 0 ≤ kCat * z 3 - (z 4 + z 5) * f (z 1) - D t * z 1
    rw [hi, hf_zero, mul_zero, sub_zero, mul_zero, sub_zero]
    exact mul_nonneg hkCat (hz 3)
  · change z 2 = 0 at hi
    change 0 ≤ (1 - q) * z 4 * f (z 1) - kOn * z 2 * z 0 + kOff * z 3 + kCat * z 3 - D t * z 2
    rw [hi, mul_zero, zero_mul, sub_zero, mul_zero, sub_zero]
    have := mul_nonneg (mul_nonneg (sub_pos.2 hq₁).le (hz 4)) (hf_nonneg _ (hz 1))
    have := mul_nonneg hkOff (hz 3)
    have := mul_nonneg hkCat (hz 3)
    linarith
  · change z 3 = 0 at hi
    change 0 ≤ kOn * z 2 * z 0 - kOff * z 3 - kCat * z 3 - D t * z 3
    rw [hi, mul_zero, sub_zero, mul_zero, sub_zero, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg hkOn (hz 2)) (hz 0)
  · change z 4 = 0 at hi
    change 0 ≤ z 4 * (q * f (z 1) - D t)
    rw [hi, zero_mul]
  · change z 5 = 0 at hi
    change 0 ≤ z 5 * (f (z 1) - D t)
    rw [hi, zero_mul]

end ComplexField

/-- **Washout with an enzyme–substrate complex.** Let `f : ℝ → ℝ` be continuously
differentiable, with `f(p) ≥ 0` for `p ≥ 0` and `f(0) = 0`. Let `0 < q < 1` and
`k_on, k_off, k_cat ≥ 0`, and let the dilution rate `D` and the inflow concentration `S₀`
satisfy `0 < D_min ≤ D(t) ≤ D_max` and `0 ≤ S₀(t) ≤ S_max` for `t ≥ 0`. Let `y` be a solution
on `[0, ∞)` of `complexField f q kOn kOff kCat D S₀`, with derivatives within `[0, ∞)`, whose
initial state is nonnegative with a cheater present, `x₂(0) = y 0 5 > 0`. Then `y t` is
nonnegative for every `t ≥ 0`, and every coordinate other than the unprocessed nutrient, that is
`p`, `e`, `c`, `x₁` and `x₂`, tends to `0` as `t → ∞`.

Schuster, Foxall, Finch, Smith and De Leenheer state that the conclusion of their Theorem 1,
`(p, e, x₁, x₂) → (0, 0, 0, 0)`, remains valid for this system (Results, after Eq. (11); S2
Appendix, under H2).

Source: M. Schuster, E. Foxall, D. Finch, H. Smith and P. De Leenheer, "Tragedy of the commons in
the chemostat", PLoS ONE 12 (2017) e0186119, Results, Eqs. (6)–(11), and S2 Appendix. -/
theorem complex_tendsto_zero_of_cheater_pos {f : ℝ → ℝ} {q kOn kOff kCat Dmin Dmax Smax : ℝ}
    {D S₀ : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf_nonneg : ∀ p, 0 ≤ p → 0 ≤ f p) (hf_zero : f 0 = 0)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hkOn : 0 ≤ kOn) (hkOff : 0 ≤ kOff) (hkCat : 0 ≤ kCat)
    (hDmin : 0 < Dmin) (hD : ∀ t, 0 ≤ t → Dmin ≤ D t ∧ D t ≤ Dmax)
    (hS₀ : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ S₀ t ≤ Smax)
    {y : ℝ → Fin 6 → ℝ} (hy : IsIntegralCurveOn y (complexField f q kOn kOff kCat D S₀) (Ici 0))
    (hy₀ : ∀ i, 0 ≤ y 0 i) (hcheater : 0 < y 0 5) :
    (∀ t, 0 ≤ t → ∀ i, 0 ≤ y t i) ∧ ∀ i, i ≠ 0 → Tendsto (fun t => y t i) atTop (𝓝 0) := by
  have hD' : ∀ t, 0 ≤ t → 0 ≤ D t ∧ D t ≤ Dmax := fun t ht =>
    ⟨hDmin.le.trans (hD t ht).1, (hD t ht).2⟩
  have hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ y t i := by
    intro t ht
    refine preserves_nonnegative_of_lipschitzOnWith_of_inward ordConnected_Ici
      (fun s hs u hu hsu R => ?_) (fun s hs z hz i hi => complexField_inward hf_nonneg hf_zero
        hq₁ hkOn hkOff hkCat (hD' s hs).1 (hS₀ s hs).1 z hz i hi) hy (mem_Ici.2 le_rfl) hy₀ t ht ht
    obtain ⟨L, hL⟩ := lipschitzOnWith_split
      (contDiff_complexReaction (q := q) (kOn := kOn) (kOff := kOff) (kCat := kCat) hf)
      (c := fun t => S₀ t • Pi.single 0 1) hD' s hs u hu hsu R
    exact ⟨L, fun t ht => by rw [complexField_eq_reaction]; exact hL t ht⟩
  have hderiv : ∀ t, 0 < t → ∀ i,
      HasDerivAt (fun s => y s i) (complexField f q kOn kOff kCat D S₀ t (y t) i) t :=
    fun t ht i => hasDerivAt_pi.1 ((hy t ht.le).hasDerivAt (Ici_mem_nhds ht)) i
  -- The total mass `s + p + e + 2 c + x₁ + x₂` bounds the solution.
  let m : ℝ → ℝ := fun t => y t 0 + y t 1 + y t 2 + 2 * y t 3 + y t 4 + y t 5
  set M := |m 1| + Dmax * Smax / Dmin with hMdef
  have hm : ∀ t, 1 ≤ t → m t ≤ M := by
    intro t ht
    have hDmax : 0 ≤ Dmax := (hD' 0 le_rfl).1.trans (hD' 0 le_rfl).2
    have hGm : 0 ≤ Dmax * Smax := mul_nonneg hDmax ((hS₀ 0 le_rfl).1.trans (hS₀ 0 le_rfl).2)
    have h := le_of_decay_from (w := m) (a := D) (g := fun t => D t * S₀ t) (T := 1) hDmin hGm
      (fun s hs => by
        have hs0 : 0 < s := by linarith
        refine ((((((hderiv s hs0 0).add (hderiv s hs0 1)).add (hderiv s hs0 2)).add
          ((hderiv s hs0 3).const_mul 2)).add (hderiv s hs0 4)).add
          (hderiv s hs0 5)).congr_deriv ?_
        simp only [complexField_apply_zero, complexField_apply_one, complexField_apply_two,
          complexField_apply_three, complexField_apply_four, complexField_apply_five, m]
        ring)
      (fun s hs => (hD s (by linarith)).1)
      (fun s hs => mul_le_mul (hD' s (by linarith)).2 (hS₀ s (by linarith)).2
        (hS₀ s (by linarith)).1 hDmax) ht
    have hexp : exp (-Dmin * (t - 1)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    nlinarith [abs_nonneg (m 1)]
  have hX₂_le : ∀ t, 1 ≤ t → y t 5 ≤ M := fun t ht => by
    have hmt := hm t ht
    have ht0 : 0 ≤ t := by linarith
    have h0 := hnn t ht0 0
    have h1 := hnn t ht0 1
    have h2 := hnn t ht0 2
    have h3 := hnn t ht0 3
    have h4 := hnn t ht0 4
    simp only [m] at hmt
    linarith
  have hX₂pos : ∀ t, 0 ≤ t → 0 < y t 5 := fun t ht =>
    pos_of_neg_mul_le_hasDerivWithinAt (u := fun s => y s 5)
      (u' := fun s => complexField f q kOn kOff kCat D S₀ s (y s) 5) (k := Dmax)
      (fun s hs => hasDerivWithinAt_pi.1 (hy s hs) 5)
      (fun s hs => by
        simp only [complexField_apply_five]
        nlinarith [hnn s hs 5, hf_nonneg _ (hnn s hs 1), (hD' s hs).2]) hcheater ht
  -- `W = e + c` has the equation of the enzyme, and `k_cat c ≤ k_cat W`.
  have hH : Tendsto (fun t => y t 2 + y t 3) atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ t in atTop, kCat * y t 3 ≤ ε := by
    intro hW ε hε
    have hk : Tendsto (fun t => kCat * (y t 2 + y t 3)) atTop (𝓝 0) := by
      simpa using hW.const_mul kCat
    filter_upwards [eventually_ge_atTop (0 : ℝ), hk.eventually (ge_mem_nhds hε)] with t ht hkt
    have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hnn t ht 2) : y t 3 ≤ y t 2 + y t 3)
      hkCat
    linarith
  obtain ⟨h₁, h₂, h₃, h₄⟩ := core (F := f) (D := D) (X₁ := fun t => y t 4)
    (X₂ := fun t => y t 5) (W := fun t => y t 2 + y t 3) (P := fun t => y t 1)
    (g := fun t => kCat * y t 3 - (y t 4 + y t 5) * f (y t 1))
    (H := fun t => kCat * y t 3) (B := M)
    hf.continuous.continuousAt hf_zero hq₀ hq₁ hDmin (fun t ht => (hD t ht).1)
    (fun t ht => hnn t ht 4) hX₂pos (fun t ht => hnn t ht 1) hX₂_le
    (fun t ht => hderiv t ht 4) (fun t ht => hderiv t ht 5)
    (fun t ht => ((hderiv t ht 2).add (hderiv t ht 3)).congr_deriv (by
      simp only [complexField_apply_two, complexField_apply_three]; ring))
    (fun t ht => (hderiv t ht 1).congr_deriv (by simp only [complexField_apply_one]; ring))
    (fun t ht => by
      have := mul_nonneg (add_nonneg (hnn t ht 4) (hnn t ht 5)) (hf_nonneg _ (hnn t ht 1))
      linarith)
    hH
  have hpart : ∀ i, (∀ t, 0 ≤ t → y t i ≤ y t 2 + y t 3) →
      Tendsto (fun t => y t i) atTop (𝓝 0) := fun i hi =>
    squeeze_zero' (eventually_atTop.2 ⟨0, fun t ht => hnn t ht i⟩)
      (eventually_atTop.2 ⟨0, fun t ht => hi t ht⟩) h₂
  refine ⟨hnn, fun i hi => ?_⟩
  fin_cases i
  · exact absurd rfl hi
  · exact h₃
  · exact hpart 2 fun t ht => le_add_of_nonneg_right (hnn t ht 3)
  · exact hpart 3 fun t ht => le_add_of_nonneg_left (hnn t ht 2)
  · exact h₁
  · exact h₄

end Domains.Biology.Dynamics.PublicGoodChemostat
