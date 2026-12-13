/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Analysis.ODE.DiscreteDelay

/-!
# Global threshold dynamics of the competition-consistent delayed logistic equation

This module proves `global_threshold_dynamics` for the delayed logistic equation with
competition-consistent delay,
`x'(t) = γ x(t - τ) exp (-μ τ - κ ∫_{t-τ}^t x) - μ x(t) - κ x(t)²`, for `γ, μ, κ, τ > 0`.
Solutions from continuous positive histories exist globally and stay positive. A positive
equilibrium exists exactly when `R₀ = γ exp (-μ τ) / μ > 1`. If `R₀ ≤ 1`, every solution from a
nonnegative history tends to `0`, and if `R₀ < 1`, `0` is globally asymptotically stable for
nonnegative histories. If `R₀ > 1`, the positive equilibrium is unique and globally asymptotically
stable for positive histories. Every solution from a positive history converges to a constant,
`R₀` strictly decreases in the delay, and `R₀ ≤ 1` exactly when `τ ≥ log (γ / μ) / μ`.

## Proof

Along a solution, `Y = γ exp (-μ τ - κ I) - μ - κ x` with `I(t) = ∫_{t-τ}^t x` satisfies
`Y' = -κ x Y`, so `Y exp (κ ∫ x)` is constant and the equation reads
`x' = (μ + κ x) (x(t - τ) - x) + Y x(t - τ)` with an integrable perturbation `Y x(t - τ)`. Delay
barriers bound the solution and keep the extrema over windows of length `τ` within the integral of
that perturbation, and an argument on the oscillation of these extrema shows that the solution
converges. The limit is a positive equilibrium or `0`; for a positive history and `R₀ > 1`, `Y`
stays positive, the minimum over a window cannot decrease, and the limit is not `0`. Existence
uses a truncated system and the method of steps of `MathlibExt.Analysis.ODE.DiscreteDelay`.

## References

* C.-J. Lin, T.-H. Hsu and G. S. K. Wolkowicz, "Population Growth and Competition Models with
  Decay and Competition Consistent Delay", arXiv:2106.08205v1 (2021), Section 2 (equation (9),
  the threshold (13), Lemma 1 and Theorem 1). The quantity `Y` is the paper's; the convergence
  argument is derived here, in place of the paper's use of chain transitive sets.
-/

@[expose] public section

namespace WantedExt.Biology.CompetitionConsistentDelayedLogisticWanted

open Set Filter
open scoped Topology

/-- The basic reproduction number `γ exp (-μ τ) / μ`. -/
noncomputable def reproductionNumber (γ μ τ : ℝ) : ℝ :=
  γ * Real.exp (-μ * τ) / μ

/-- The extinction delay `log (γ / μ) / μ`. -/
noncomputable def extinctionDelay (γ μ : ℝ) : ℝ :=
  Real.log (γ / μ) / μ

/-- Continuous nonnegative initial data on the entire history interval. -/
def NonnegativeHistory (τ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Icc (-τ) 0) ∧ ∀ s ∈ Icc (-τ) 0, 0 ≤ φ s

/-- Continuous strictly positive initial data on the entire history interval. -/
def PositiveHistory (τ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Icc (-τ) 0) ∧ ∀ s ∈ Icc (-τ) 0, 0 < φ s

/-- A global solution with history `φ`: a function `x`, continuous on `[-τ, ∞)`, with
`x = φ` on `[-τ, 0]` and, as a right derivative at every `t ≥ 0`,
$$x'(t) = \gamma\, x(t-\tau)\exp\Big(-\mu\tau - \kappa\int_{t-\tau}^{t} x(v)\,dv\Big)
- \mu x(t) - \kappa x(t)^2.$$ -/
structure IsSolution (γ μ κ τ : ℝ) (φ x : ℝ → ℝ) : Prop where
  eqOn_history : EqOn x φ (Icc (-τ) 0)
  continuousOn : ContinuousOn x (Ici (-τ))
  hasDerivWithinAt : ∀ t, 0 ≤ t →
    HasDerivWithinAt x
      (γ * x (t - τ) * Real.exp (-μ * τ - κ * ∫ v in (t - τ)..t, x v) -
        μ * x t - κ * (x t) ^ 2) (Ici t) t

/-- A positive constant equilibrium: a number `c > 0` with
$\gamma \exp(-\mu\tau - \kappa\tau c) = \mu + \kappa c$, the recruitment-balance equation. -/
def IsPositiveEquilibrium (γ μ κ τ c : ℝ) : Prop :=
  0 < c ∧ γ * Real.exp (-μ * τ - κ * τ * c) = μ + κ * c

/-- Global asymptotic stability relative to a class of histories: Lyapunov stability
under uniform history perturbations, together with attraction of every global solution
from that class. The future bound also covers the initial history. -/
def GloballyAsymptoticallyStable (γ μ κ τ c : ℝ)
    (admissible : (ℝ → ℝ) → Prop) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ φ x : ℝ → ℝ, admissible φ → IsSolution γ μ κ τ φ x →
    (∀ s ∈ Icc (-τ) 0, |φ s - c| ≤ δ) →
    ∀ t, -τ ≤ t → |x t - c| ≤ ε) ∧
  (∀ φ x : ℝ → ℝ, admissible φ → IsSolution γ μ κ τ φ x →
    Tendsto x atTop (𝓝 c))

/-! ### Window integrals -/

/-- The extension `v ↦ x(max v (-τ))` of a function given on `[-τ, ∞)` to all of `ℝ`. -/
private noncomputable def ext (τ : ℝ) (x : ℝ → ℝ) (v : ℝ) : ℝ := x (max v (-τ))

private theorem continuous_ext {τ : ℝ} {x : ℝ → ℝ} (hx : ContinuousOn x (Ici (-τ))) :
    Continuous (ext τ x) :=
  hx.comp_continuous (continuous_id.max continuous_const) fun v => mem_Ici.2 (le_max_right v (-τ))

private theorem ext_of_le {τ v : ℝ} {x : ℝ → ℝ} (hv : -τ ≤ v) : ext τ x v = x v := by
  simp [ext, max_eq_left hv]

/-- The primitive `u ↦ ∫_{-τ}^u x` of the extension. -/
private noncomputable def prim (τ : ℝ) (x : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v in (-τ)..u, ext τ x v

private theorem hasDerivAt_prim {τ : ℝ} {x : ℝ → ℝ} (hx : ContinuousOn x (Ici (-τ))) (u : ℝ) :
    HasDerivAt (prim τ x) (ext τ x u) u :=
  ((continuous_ext hx).integral_hasStrictDerivAt (-τ) u).hasDerivAt

private theorem continuous_prim {τ : ℝ} {x : ℝ → ℝ} (hx : ContinuousOn x (Ici (-τ))) :
    Continuous (prim τ x) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_prim hx u).continuousAt

/-- The window integral is a difference of primitives. -/
private theorem window_eq {τ t : ℝ} {x : ℝ → ℝ} (hτ : 0 ≤ τ) (hx : ContinuousOn x (Ici (-τ)))
    (ht : 0 ≤ t) : ∫ v in (t - τ)..t, x v = prim τ x t - prim τ x (t - τ) := by
  rw [prim, prim, intervalIntegral.integral_interval_sub_left
    ((continuous_ext hx).intervalIntegrable _ _) ((continuous_ext hx).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le (by linarith)] at hv
  exact (ext_of_le (by linarith [hv.1])).symm

/-- For `x ≥ 0` on `[-τ, ∞)`, the primitive is nondecreasing. -/
private theorem monotone_prim {τ : ℝ} {x : ℝ → ℝ} (hx : ContinuousOn x (Ici (-τ)))
    (hnn : ∀ s, -τ ≤ s → 0 ≤ x s) : Monotone (prim τ x) := by
  intro u v huv
  have hc := continuous_ext hx
  have h1 := intervalIntegral.integral_add_adjacent_intervals (a := -τ) (b := u) (c := v)
    (μ := MeasureTheory.volume) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have : 0 ≤ ∫ w in u..v, ext τ x w :=
    intervalIntegral.integral_nonneg huv fun w _ => hnn _ (le_max_right w (-τ))
  simp only [prim]
  linarith

/-! ### Delay barriers -/

/-- **A delay barrier.** Let `τ > 0`, let `x` be continuous on `[t₀ - τ, ∞)` with right derivative
`x'` at every `s ≥ t₀`, and let `D ≥ 0` be continuous and nondecreasing on `[t₀, ∞)` with right
derivative `d`. If `x ≤ B` on `[t₀ - τ, t₀]` and `x'(s) ≤ d(s)` whenever `x(s - τ) ≤ x(s)` and
`B + D(s) ≤ x(s)`, then `x ≤ B + D` on `[t₀, ∞)`. -/
private theorem le_add_of_delay {x x' D d : ℝ → ℝ} {t₀ τ B : ℝ} (hτ : 0 < τ)
    (hx : ContinuousOn x (Ici (t₀ - τ)))
    (hxd : ∀ s, t₀ ≤ s → HasDerivWithinAt x (x' s) (Ici s) s)
    (hD : ContinuousOn D (Ici t₀)) (hDd : ∀ s, t₀ ≤ s → HasDerivWithinAt D (d s) (Ici s) s)
    (hDmono : MonotoneOn D (Ici t₀)) (hD0 : ∀ s, t₀ ≤ s → 0 ≤ D s)
    (hbound : ∀ s, t₀ ≤ s → x (s - τ) ≤ x s → B + D s ≤ x s → x' s ≤ d s)
    (hB : ∀ s ∈ Icc (t₀ - τ) t₀, x s ≤ B) :
    ∀ s, t₀ ≤ s → x s ≤ B + D s := by
  have key : ∀ ε, 0 < ε → ∀ n : ℕ, ∀ s ∈ Icc t₀ (t₀ + n * τ),
      x s ≤ B + D s + ε * (1 + (s - t₀)) := by
    intro ε hε n
    induction n with
    | zero =>
      intro s hs
      have : s = t₀ := le_antisymm (by simpa using hs.2) hs.1
      subst this
      have := hB s ⟨by linarith, le_rfl⟩
      have := hD0 s le_rfl
      nlinarith
    | succ n ih =>
      intro s hs
      rcases le_or_gt s (t₀ + n * τ) with h | h
      · exact ih s ⟨hs.1, h⟩
      set a₀ := t₀ + n * τ
      have ha₀ : t₀ ≤ a₀ := by
        have : (0 : ℝ) ≤ n * τ := by positivity
        linarith
      have hstep : ∀ u ∈ Icc a₀ (t₀ + (n + 1 : ℕ) * τ), x u ≤ B + D u + ε * (1 + (u - t₀)) := by
        have hBc : ContinuousOn (fun u => B + D u + ε * (1 + (u - t₀)))
            (Icc a₀ (t₀ + (n + 1 : ℕ) * τ)) :=
          ((continuousOn_const.add (hD.mono fun u (hu : u ∈ Icc a₀ (t₀ + (n + 1 : ℕ) * τ)) =>
            (ha₀.trans hu.1 : t₀ ≤ u))).add
            (continuousOn_const.mul
              (continuousOn_const.add (continuousOn_id.sub continuousOn_const))))
        have hB' : ∀ u ∈ Ico a₀ (t₀ + (n + 1 : ℕ) * τ), HasDerivWithinAt
            (fun u => B + D u + ε * (1 + (u - t₀))) (d u + ε) (Ici u) u := fun u hu => by
          have h1 : HasDerivWithinAt (fun u => ε * (1 + (u - t₀))) ε (Ici u) u := by
            simpa using
              ((((hasDerivAt_id u).sub_const t₀).const_add 1).const_mul ε).hasDerivWithinAt
          exact ((hDd u (ha₀.trans hu.1)).const_add B).add h1
        refine image_le_of_deriv_right_lt_deriv_boundary' (a := a₀) (b := t₀ + (n + 1 : ℕ) * τ)
          (f := x) (f' := x') (B := fun u => B + D u + ε * (1 + (u - t₀)))
          (B' := fun u => d u + ε)
          (hx.mono fun u hu => by have := hu.1; simp only [mem_Ici]; linarith)
          (fun u hu => hxd u (ha₀.trans hu.1)) (ih a₀ ⟨ha₀, le_rfl⟩) hBc hB' (fun u hu hxu => ?_)
        have hu0 : t₀ ≤ u := ha₀.trans hu.1
        have hdel : x (u - τ) ≤ x u := by
          rcases le_or_gt (u - τ) t₀ with h1 | h1
          · have h2 := hB (u - τ) ⟨by linarith [hu.1], h1⟩
            have := hD0 u hu0
            rw [hxu]; nlinarith
          · have h3 : u - τ ∈ Icc t₀ (t₀ + n * τ) := by
              refine ⟨h1.le, ?_⟩
              have := hu.2; push_cast at this; linarith
            have h4 := ih (u - τ) h3
            have h5 := hDmono (mem_Ici.2 h1.le) (mem_Ici.2 hu0) (by linarith)
            rw [hxu]; nlinarith
        have := hbound u hu0 hdel (by rw [hxu]; nlinarith)
        linarith
      exact hstep s ⟨h.le, hs.2⟩
  intro s hs
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((s - t₀) / τ)
  have hsn : s ≤ t₀ + n * τ := by
    rw [div_lt_iff₀ hτ] at hn; linarith
  have hc : 0 < 1 + (s - t₀) := by linarith
  have := key (ε / (1 + (s - t₀))) (div_pos hε hc) n s ⟨hs, hsn⟩
  rwa [div_mul_cancel₀ _ hc.ne'] at this

/-- **A constant delay barrier.** If `x ≤ B` on `[t₀ - τ, t₀]` and `x'(s) ≤ 0` whenever
`x(s - τ) ≤ x(s)` and `B ≤ x(s)`, then `x ≤ B` on `[t₀ - τ, ∞)`. -/
private theorem le_of_delay {x x' : ℝ → ℝ} {t₀ τ B : ℝ} (hτ : 0 < τ)
    (hx : ContinuousOn x (Ici (t₀ - τ)))
    (hxd : ∀ s, t₀ ≤ s → HasDerivWithinAt x (x' s) (Ici s) s)
    (hbound : ∀ s, t₀ ≤ s → x (s - τ) ≤ x s → B ≤ x s → x' s ≤ 0)
    (hB : ∀ s ∈ Icc (t₀ - τ) t₀, x s ≤ B) :
    ∀ s, t₀ - τ ≤ s → x s ≤ B := by
  intro s hs
  rcases le_or_gt s t₀ with h | h
  · exact hB s ⟨hs, h⟩
  have := le_add_of_delay (D := fun _ => 0) (d := fun _ => 0) hτ hx hxd continuousOn_const
    (fun s _ => hasDerivWithinAt_const s _ 0) (fun _ _ _ _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun s hs h1 h2 => hbound s hs h1 (by simpa using h2)) hB s h.le
  simpa using this

/-! ### Convergence for a positive delayed feedback -/

/-- **Decay towards a lower delayed level.** On `[s₁, s₂]`, if `x' ≤ a (c - x) + d` where
`a₀ ≤ a`, `x(s₁) ≤ c + h` with `h ≥ 0`, and `d` is the right derivative of a nondecreasing `D`,
then `x(s) ≤ c + h e^{-a₀ (s - s₁)} + (D s - D s₁)`. -/
private theorem le_exp_profile {x x' D d a : ℝ → ℝ} {s₁ s₂ c h a₀ : ℝ} (ha₀ : 0 ≤ a₀) (hh : 0 ≤ h)
    (hx : ContinuousOn x (Icc s₁ s₂))
    (hxd : ∀ s ∈ Ico s₁ s₂, HasDerivWithinAt x (x' s) (Ici s) s)
    (hD : ContinuousOn D (Icc s₁ s₂)) (hDd : ∀ s ∈ Ico s₁ s₂, HasDerivWithinAt D (d s) (Ici s) s)
    (hDmono : MonotoneOn D (Icc s₁ s₂))
    (ha : ∀ s ∈ Ico s₁ s₂, a₀ ≤ a s)
    (hbound : ∀ s ∈ Ico s₁ s₂, x' s ≤ a s * (c - x s) + d s)
    (h₀ : x s₁ ≤ c + h) :
    ∀ s ∈ Icc s₁ s₂, x s ≤ c + h * Real.exp (-a₀ * (s - s₁)) + (D s - D s₁) := by
  have key : ∀ ε, 0 < ε → ∀ s ∈ Icc s₁ s₂,
      x s ≤ c + h * Real.exp (-a₀ * (s - s₁)) + (D s - D s₁) + ε * (1 + (s - s₁)) := by
    intro ε hε
    have hBd : ∀ s, HasDerivAt (fun s => c + h * Real.exp (-a₀ * (s - s₁)) + ε * (1 + (s - s₁)))
        (h * (Real.exp (-a₀ * (s - s₁)) * (-a₀)) + ε) s := fun s => by
      have h1 : HasDerivAt (fun s => -a₀ * (s - s₁)) (-a₀) s := by
        simpa using ((hasDerivAt_id s).sub_const s₁).const_mul (-a₀)
      have h2 := (h1.exp.const_mul h).const_add c
      have h3 : HasDerivAt (fun s => ε * (1 + (s - s₁))) ε s := by
        simpa using (((hasDerivAt_id s).sub_const s₁).const_add 1).const_mul ε
      exact h2.add h3
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := x) (f' := x')
      (B := fun s => c + h * Real.exp (-a₀ * (s - s₁)) + (D s - D s₁) + ε * (1 + (s - s₁)))
      (B' := fun s => h * (Real.exp (-a₀ * (s - s₁)) * (-a₀)) + d s + ε) hx hxd ?_ ?_ ?_ ?_
    · simp only [sub_self, mul_zero, Real.exp_zero, mul_one, add_zero]
      linarith
    · have hc : ContinuousOn (fun s => c + h * Real.exp (-a₀ * (s - s₁)) + ε * (1 + (s - s₁)))
          (Icc s₁ s₂) := fun s _ => (hBd s).continuousAt.continuousWithinAt
      have := hc.add (hD.sub (continuousOn_const (c := D s₁)))
      refine this.congr fun s _ => ?_
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    · intro s hs
      have := (hBd s).hasDerivWithinAt.fun_add ((hDd s hs).sub_const (D s₁))
      convert this using 1
      · funext u; ring
      · ring
    · intro s hs hxs
      have hmono := hDmono ⟨le_rfl, hs.1.trans hs.2.le⟩ ⟨hs.1, hs.2.le⟩ hs.1
      have hE := Real.exp_pos (-a₀ * (s - s₁))
      have hgap : 0 ≤ x s - c := by
        rw [hxs]
        have : 0 ≤ ε * (1 + (s - s₁)) := by have := hs.1; nlinarith
        nlinarith [mul_nonneg hh hE.le]
      have h1 := hbound s hs
      have h2 : a s * (c - x s) ≤ a₀ * (c - x s) :=
        mul_le_mul_of_nonpos_right (ha s hs) (by linarith)
      have h3 : a₀ * (c - x s) = -a₀ * (h * Real.exp (-a₀ * (s - s₁))) -
          a₀ * ((D s - D s₁) + ε * (1 + (s - s₁))) := by rw [hxs]; ring
      have h4 : 0 ≤ a₀ * ((D s - D s₁) + ε * (1 + (s - s₁))) := by
        have : 0 ≤ ε * (1 + (s - s₁)) := by have := hs.1; nlinarith
        have := sub_nonneg.2 hmono
        positivity
      nlinarith
  intro s hs
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < 1 + (s - s₁) := by linarith [hs.1]
  have := key (ε / (1 + (s - s₁))) (div_pos hε hc) s hs
  rwa [div_mul_cancel₀ _ hc.ne'] at this



/-- **Slow rise towards an upper delayed level.** On `[s₂, s₃]`, if `x' ≤ a (c - x) + d` where
`0 ≤ a ≤ a₁`, `x(s₂) ≤ c - g` with `g ≥ 0`, and `d` is the right derivative of a nondecreasing `D`,
then `x(s) ≤ c - g e^{-a₁ (s - s₂)} + (D s - D s₂)`. -/
private theorem le_rise_profile {x x' D d a : ℝ → ℝ} {s₂ s₃ c g a₁ : ℝ} (hg : 0 ≤ g)
    (hx : ContinuousOn x (Icc s₂ s₃))
    (hxd : ∀ s ∈ Ico s₂ s₃, HasDerivWithinAt x (x' s) (Ici s) s)
    (hD : ContinuousOn D (Icc s₂ s₃)) (hDd : ∀ s ∈ Ico s₂ s₃, HasDerivWithinAt D (d s) (Ici s) s)
    (hDmono : MonotoneOn D (Icc s₂ s₃))
    (ha : ∀ s ∈ Ico s₂ s₃, 0 ≤ a s ∧ a s ≤ a₁)
    (hbound : ∀ s ∈ Ico s₂ s₃, x' s ≤ a s * (c - x s) + d s)
    (h₀ : x s₂ ≤ c - g) :
    ∀ s ∈ Icc s₂ s₃, x s ≤ c - g * Real.exp (-a₁ * (s - s₂)) + (D s - D s₂) := by
  have key : ∀ ε, 0 < ε → ∀ s ∈ Icc s₂ s₃,
      x s ≤ c - g * Real.exp (-a₁ * (s - s₂)) + (D s - D s₂) + ε * (1 + (s - s₂)) := by
    intro ε hε
    have hBd : ∀ s, HasDerivAt (fun s => c - g * Real.exp (-a₁ * (s - s₂)) + ε * (1 + (s - s₂)))
        (-(g * (Real.exp (-a₁ * (s - s₂)) * (-a₁))) + ε) s := fun s => by
      have h1 : HasDerivAt (fun s => -a₁ * (s - s₂)) (-a₁) s := by
        simpa using ((hasDerivAt_id s).sub_const s₂).const_mul (-a₁)
      have h2 := (h1.exp.const_mul g).const_sub c
      have h3 : HasDerivAt (fun s => ε * (1 + (s - s₂))) ε s := by
        simpa using (((hasDerivAt_id s).sub_const s₂).const_add 1).const_mul ε
      exact h2.add h3
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := x) (f' := x')
      (B := fun s => c - g * Real.exp (-a₁ * (s - s₂)) + (D s - D s₂) + ε * (1 + (s - s₂)))
      (B' := fun s => -(g * (Real.exp (-a₁ * (s - s₂)) * (-a₁))) + d s + ε) hx hxd ?_ ?_ ?_ ?_
    · simp only [sub_self, mul_zero, Real.exp_zero, mul_one, add_zero]
      linarith
    · have hc : ContinuousOn (fun s => c - g * Real.exp (-a₁ * (s - s₂)) + ε * (1 + (s - s₂)))
          (Icc s₂ s₃) := fun s _ => (hBd s).continuousAt.continuousWithinAt
      have := hc.add (hD.sub (continuousOn_const (c := D s₂)))
      refine this.congr fun s _ => ?_
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    · intro s hs
      have := (hBd s).hasDerivWithinAt.fun_add ((hDd s hs).sub_const (D s₂))
      convert this using 1
      · funext u; ring
      · ring
    · intro s hs hxs
      have hmono := hDmono ⟨le_rfl, hs.1.trans hs.2.le⟩ ⟨hs.1, hs.2.le⟩ hs.1
      have hE := Real.exp_pos (-a₁ * (s - s₂))
      have hε' : 0 ≤ ε * (1 + (s - s₂)) := by have := hs.1; nlinarith
      have h1 := hbound s hs
      obtain ⟨ha0, ha1⟩ := ha s hs
      -- `c - x s = g e - (ΔD + ε(...))`
      have hcx : c - x s = g * Real.exp (-a₁ * (s - s₂)) - ((D s - D s₂) + ε * (1 + (s - s₂))) := by
        rw [hxs]; ring
      have h2 : a s * (c - x s) ≤ a₁ * (g * Real.exp (-a₁ * (s - s₂))) := by
        rw [hcx]
        have hge : 0 ≤ g * Real.exp (-a₁ * (s - s₂)) := mul_nonneg hg hE.le
        have hD' : 0 ≤ (D s - D s₂) + ε * (1 + (s - s₂)) := by linarith [sub_nonneg.2 hmono]
        nlinarith [mul_le_mul_of_nonneg_right ha1 hge, mul_nonneg ha0 hD']
      nlinarith
  intro s hs
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < 1 + (s - s₂) := by linarith [hs.1]
  have := key (ε / (1 + (s - s₂))) (div_pos hε hc) s hs
  rwa [div_mul_cancel₀ _ hc.ne'] at this


/-- The arithmetic of the contradiction. -/
private theorem arith_gap {osc q E η : ℝ} (hosc : 0 < osc) (hq : 0 < q) (hq1 : q ≤ 1) (hE : 0 < E)
    (hE1 : E ≤ 1) (hη : η = osc * q * E / 40) :
    0 ≤ 3 / 4 * osc - 3 * η ∧ 0 ≤ (3 / 4 * osc - 3 * η) * q - η ∧
      26 * η ≤ ((3 / 4 * osc - 3 * η) * q - η) * E := by
  have hqE : q * E ≤ 1 := by nlinarith
  have hoq : 0 < osc * q := mul_pos hosc hq
  have h1 : osc * q * (q * E) ≤ osc * q := mul_le_of_le_one_right hoq.le hqE
  have h2 : osc * q * E ≤ osc * q := mul_le_of_le_one_right hoq.le hE1
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have h30 : 3 / 4 * osc * q * E = 30 * η := by rw [hη]; ring
  have hηqE : η * (q * E) ≤ η := mul_le_of_le_one_right hη0 hqE
  have hηE : η * E ≤ η := mul_le_of_le_one_right hη0 hE1
  refine ⟨?_, ?_, ?_⟩
  · have : η ≤ osc / 40 := by
      rw [hη]
      have : osc * q * E ≤ osc := by nlinarith
      linarith
    linarith
  · have e : (3 / 4 * osc - 3 * η) * q - η =
        3 / 4 * (osc * q) - 3 / 40 * (osc * q * (q * E)) - 1 / 40 * (osc * q * E) := by
      rw [hη]; ring
    rw [e]
    linarith
  · have e : ((3 / 4 * osc - 3 * η) * q - η) * E = 3 / 4 * osc * q * E - 3 * (η * (q * E)) -
        η * E := by ring
    rw [e]
    linarith

/-- Window maximum. -/
private noncomputable def wmax (x : ℝ → ℝ) (τ t : ℝ) : ℝ := sSup (x '' Icc (t - τ) t)

/-- Window minimum. -/
private noncomputable def wmin (x : ℝ → ℝ) (τ t : ℝ) : ℝ := sInf (x '' Icc (t - τ) t)

/-- A window `[t - τ, t]` of a continuous function has a nonempty bounded image. -/
private theorem window_facts {x : ℝ → ℝ} {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    (hx : ContinuousOn x (Ici (-τ))) :
    (x '' Icc (t - τ) t).Nonempty ∧ BddAbove (x '' Icc (t - τ) t) ∧
      BddBelow (x '' Icc (t - τ) t) := by
  have hc : IsCompact (x '' Icc (t - τ) t) :=
    isCompact_Icc.image_of_continuousOn (hx.mono fun s hs => by
      simp only [mem_Ici]; linarith [hs.1])
  exact ⟨(nonempty_Icc.2 (by linarith)).image _, hc.bddAbove, hc.bddBelow⟩

/-- A value in the window is at most the window maximum. -/
private theorem le_wmax {x : ℝ → ℝ} {τ t s : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    (hx : ContinuousOn x (Ici (-τ))) (hs : s ∈ Icc (t - τ) t) : x s ≤ wmax x τ t :=
  le_csSup (window_facts hτ ht hx).2.1 ⟨s, hs, rfl⟩

/-- A value in the window is at least the window minimum. -/
private theorem wmin_le {x : ℝ → ℝ} {τ t s : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    (hx : ContinuousOn x (Ici (-τ))) (hs : s ∈ Icc (t - τ) t) : wmin x τ t ≤ x s :=
  csInf_le (window_facts hτ ht hx).2.2 ⟨s, hs, rfl⟩

/-- A bound on the window bounds the window maximum. -/
private theorem wmax_le {x : ℝ → ℝ} {τ t B : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    (hx : ContinuousOn x (Ici (-τ))) (h : ∀ s ∈ Icc (t - τ) t, x s ≤ B) : wmax x τ t ≤ B :=
  csSup_le (window_facts hτ ht hx).1 (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)

/-- A lower bound on the window bounds the window minimum. -/
private theorem le_wmin {x : ℝ → ℝ} {τ t B : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    (hx : ContinuousOn x (Ici (-τ))) (h : ∀ s ∈ Icc (t - τ) t, B ≤ x s) : B ≤ wmin x τ t :=
  le_csInf (window_facts hτ ht hx).1 (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)

/-- **Convergence for positive delayed feedback.** If `x' = a (x(s - τ) - x(s)) + r` with
`a₀ ≤ a ≤ a₁`, `a₀ > 0`, and `|r| ≤ ρ` where `ρ` is the right derivative of a bounded
nondecreasing `D`, then a bounded solution converges. -/
private theorem tendsto_of_feedback {x x' a ρ D : ℝ → ℝ} {τ a₀ a₁ C : ℝ} (hτ : 0 < τ) (ha₀ : 0 < a₀)
    (hx : ContinuousOn x (Ici (-τ)))
    (hxd : ∀ s, 0 ≤ s → HasDerivWithinAt x (x' s) (Ici s) s)
    (ha : ∀ s, 0 ≤ s → a₀ ≤ a s ∧ a s ≤ a₁)
    (hup : ∀ s, 0 ≤ s → x' s ≤ a s * (x (s - τ) - x s) + ρ s)
    (hlo : ∀ s, 0 ≤ s → a s * (x (s - τ) - x s) - ρ s ≤ x' s)
    (hD : ContinuousOn D (Ici 0)) (hDd : ∀ s, 0 ≤ s → HasDerivWithinAt D (ρ s) (Ici s) s)
    (hDmono : MonotoneOn D (Ici 0)) (hDb : ∀ s, 0 ≤ s → D s ≤ C)
    (hbdd : ∀ s, -τ ≤ s → |x s| ≤ C) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  have ha₁ : a₀ ≤ a₁ := (ha 0 le_rfl).1.trans (ha 0 le_rfl).2
  have ha₁0 : 0 < a₁ := lt_of_lt_of_le ha₀ ha₁
  -- envelopes
  have henv_up : ∀ t₀, 0 ≤ t₀ → ∀ s, t₀ ≤ s → x s ≤ wmax x τ t₀ + (D s - D t₀) := by
    intro t₀ ht₀
    exact le_add_of_delay (x := x) (x' := x') (D := fun s => D s - D t₀) (d := ρ)
      hτ (hx.mono fun s hs => by simp only [mem_Ici] at hs ⊢; linarith)
      (fun s hs => hxd s (ht₀.trans hs))
      ((hD.mono fun s hs => (ht₀.trans hs : (0:ℝ) ≤ s)).sub continuousOn_const)
      (fun s hs => (hDd s (ht₀.trans hs)).sub_const _)
      (fun u hu v hv huv => by
        have := hDmono (mem_Ici.2 (ht₀.trans hu)) (mem_Ici.2 (ht₀.trans hv)) huv
        linarith)
      (fun s hs => by
        have := hDmono (mem_Ici.2 ht₀) (mem_Ici.2 (ht₀.trans hs)) hs
        linarith)
      (fun s hs hdel _ => by
        have h1 := hup s (ht₀.trans hs)
        have h2 : a s * (x (s - τ) - x s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (ha₀.le.trans (ha s (ht₀.trans hs)).1) (by linarith)
        linarith)
      (fun s hs => le_wmax hτ ht₀ hx hs)
  have henv_lo : ∀ t₀, 0 ≤ t₀ → ∀ s, t₀ ≤ s → wmin x τ t₀ - (D s - D t₀) ≤ x s := by
    intro t₀ ht₀ s hs
    have := le_add_of_delay (x := fun s => -x s) (x' := fun s => -x' s)
      (D := fun s => D s - D t₀) (d := ρ) (B := -wmin x τ t₀)
      hτ ((hx.mono fun s hs => by simp only [mem_Ici] at hs ⊢; linarith).neg)
      (fun s hs => (hxd s (ht₀.trans hs)).neg)
      ((hD.mono fun s hs => (ht₀.trans hs : (0:ℝ) ≤ s)).sub continuousOn_const)
      (fun s hs => (hDd s (ht₀.trans hs)).sub_const _)
      (fun u hu v hv huv => by
        have := hDmono (mem_Ici.2 (ht₀.trans hu)) (mem_Ici.2 (ht₀.trans hv)) huv
        linarith)
      (fun s hs => by
        have := hDmono (mem_Ici.2 ht₀) (mem_Ici.2 (ht₀.trans hs)) hs
        linarith)
      (fun s hs hdel _ => by
        have h1 := hlo s (ht₀.trans hs)
        have h2 : 0 ≤ a s * (x (s - τ) - x s) :=
          mul_nonneg (ha₀.le.trans (ha s (ht₀.trans hs)).1) (by linarith)
        linarith)
      (fun s hs => by have := wmin_le hτ ht₀ hx hs; linarith) s hs
    linarith
  -- drift monotonicity of the window extrema
  have hmax_drift : ∀ t t', 0 ≤ t → t ≤ t' → wmax x τ t' ≤ wmax x τ t + (D t' - D t) := by
    intro t t' ht htt'
    refine wmax_le hτ (ht.trans htt') hx fun s hs => ?_
    rcases le_or_gt s t with h | h
    · have := le_wmax hτ ht hx ⟨by linarith [hs.1], h⟩
      have := hDmono (mem_Ici.2 ht) (mem_Ici.2 (ht.trans htt')) htt'
      linarith
    · have := henv_up t ht s h.le
      have := hDmono (mem_Ici.2 (ht.trans h.le)) (mem_Ici.2 (ht.trans htt')) hs.2
      linarith
  have hmin_drift : ∀ t t', 0 ≤ t → t ≤ t' → wmin x τ t - (D t' - D t) ≤ wmin x τ t' := by
    intro t t' ht htt'
    refine le_wmin hτ (ht.trans htt') hx fun s hs => ?_
    rcases le_or_gt s t with h | h
    · have := wmin_le hτ ht hx ⟨by linarith [hs.1], h⟩
      have := hDmono (mem_Ici.2 ht) (mem_Ici.2 (ht.trans htt')) htt'
      linarith
    · have := henv_lo t ht s h.le
      have := hDmono (mem_Ici.2 (ht.trans h.le)) (mem_Ici.2 (ht.trans htt')) hs.2
      linarith
  -- limits of the window extrema
  have hgmono : Monotone fun t : ℝ => D (max t 0) := fun u v huv =>
    hDmono (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max huv le_rfl)
  have hgbdd : BddAbove (range fun t : ℝ => D (max t 0)) :=
    ⟨C, by rintro _ ⟨t, rfl⟩; exact hDb _ (le_max_right _ _)⟩
  set Dsup := ⨆ t : ℝ, D (max t 0) with hDsupdef
  have hgt : Tendsto (fun t : ℝ => D (max t 0)) atTop (𝓝 Dsup) := tendsto_atTop_ciSup hgmono hgbdd
  have hDle : ∀ s, 0 ≤ s → D s ≤ Dsup := fun s hs => by
    have := le_ciSup hgbdd s
    simpa [max_eq_left hs] using this
  set f := fun t : ℝ => wmax x τ (max t 0) - D (max t 0) with hfdef
  have hfanti : Antitone f := fun u v huv => by
    have := hmax_drift (max u 0) (max v 0) (le_max_right _ _) (max_le_max huv le_rfl)
    simp only [hfdef]; linarith
  have hfbdd : BddBelow (range f) := ⟨-C - C, by
    rintro _ ⟨t, rfl⟩
    have h1 := le_wmax hτ (le_max_right t 0) hx (s := max t 0) ⟨by linarith, le_rfl⟩
    have h2 := (abs_le.1 (hbdd (max t 0) (by linarith [le_max_right t 0]))).1
    have h3 := hDb (max t 0) (le_max_right _ _)
    simp only [hfdef]; linarith⟩
  have hUt : Tendsto (fun t => wmax x τ (max t 0)) atTop (𝓝 ((⨅ t, f t) + Dsup)) := by
    have := (tendsto_atTop_ciInf hfanti hfbdd).add hgt
    refine this.congr fun t => ?_
    simp only [hfdef]; ring
  set A := (⨅ t, f t) + Dsup with hAdef
  set h := fun t : ℝ => wmin x τ (max t 0) + D (max t 0) with hhdef
  have hhmono : Monotone h := fun u v huv => by
    have := hmin_drift (max u 0) (max v 0) (le_max_right _ _) (max_le_max huv le_rfl)
    simp only [hhdef]; linarith
  have hhbdd : BddAbove (range h) := ⟨C + C, by
    rintro _ ⟨t, rfl⟩
    have h1 := wmin_le hτ (le_max_right t 0) hx (s := max t 0) ⟨by linarith, le_rfl⟩
    have h2 := (abs_le.1 (hbdd (max t 0) (by linarith [le_max_right t 0]))).2
    have h3 := hDb (max t 0) (le_max_right _ _)
    simp only [hhdef]; linarith⟩
  have hVt : Tendsto (fun t => wmin x τ (max t 0)) atTop (𝓝 ((⨆ t, h t) - Dsup)) := by
    have := (tendsto_atTop_ciSup hhmono hhbdd).sub hgt
    refine this.congr fun t => ?_
    simp only [hhdef]; ring
  set a' := (⨆ t, h t) - Dsup with ha'def
  have hVU : ∀ t, wmin x τ (max t 0) ≤ wmax x τ (max t 0) := fun t =>
    (wmin_le hτ (le_max_right t 0) hx (s := max t 0) ⟨by linarith, le_rfl⟩).trans
      (le_wmax hτ (le_max_right t 0) hx ⟨by linarith, le_rfl⟩)
  have haA : a' ≤ A := le_of_tendsto_of_tendsto' hVt hUt hVU
  have hAa : A ≤ a' := by
    by_contra hlt
    push Not at hlt
    obtain ⟨osc, hoscdef⟩ : ∃ osc, osc = A - a' := ⟨_, rfl⟩
    have hosc : 0 < osc := by linarith
    obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = 1 / (4 * a₁) := ⟨_, rfl⟩
    have hℓ : 0 < ℓ := by rw [hℓdef]; positivity
    obtain ⟨q, hqdef⟩ : ∃ q, q = 1 - Real.exp (-a₀ * ℓ) := ⟨_, rfl⟩
    have hq : 0 < q := by
      have : Real.exp (-a₀ * ℓ) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
      linarith
    have hq1 : q ≤ 1 := by have := Real.exp_pos (-a₀ * ℓ); linarith
    obtain ⟨E, hEdef⟩ : ∃ E, E = Real.exp (-a₁ * τ) := ⟨_, rfl⟩
    have hE : 0 < E := by rw [hEdef]; exact Real.exp_pos _
    have hE1 : E ≤ 1 := by rw [hEdef]; exact Real.exp_le_one_iff.2 (by nlinarith)
    obtain ⟨η, hηdef⟩ : ∃ η, η = osc * q * E / 40 := ⟨_, rfl⟩
    have hη : 0 < η := by rw [hηdef]; positivity
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hUt η hη
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.1 hVt η hη
    obtain ⟨T₃, hT₃⟩ := Metric.tendsto_atTop.1 hgt η hη
    obtain ⟨T₀, hT₀def⟩ : ∃ T₀, T₀ = max (max T₁ T₂) (max T₃ 0) := ⟨_, rfl⟩
    have hT₀0 : 0 ≤ T₀ := by rw [hT₀def]; exact le_max_of_le_right (le_max_right _ _)
    have hT₁0 : T₁ ≤ T₀ := by rw [hT₀def]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hT₂0 : T₂ ≤ T₀ := by rw [hT₀def]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have hT₃0 : T₃ ≤ T₀ := by rw [hT₀def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hU : ∀ t, T₀ ≤ t → A - η < wmax x τ t := fun t ht => by
      have h1 := hT₁ t (hT₁0.trans ht)
      rw [Real.dist_eq, abs_lt, max_eq_left (hT₀0.trans ht)] at h1
      linarith
    have hU' : ∀ t, T₀ ≤ t → wmax x τ t < A + η := fun t ht => by
      have h1 := hT₁ t (hT₁0.trans ht)
      rw [Real.dist_eq, abs_lt, max_eq_left (hT₀0.trans ht)] at h1
      linarith
    have hV : ∀ t, T₀ ≤ t → a' - η < wmin x τ t ∧ wmin x τ t < a' + η := fun t ht => by
      have h1 := hT₂ t (hT₂0.trans ht)
      rw [Real.dist_eq, abs_lt, max_eq_left (hT₀0.trans ht)] at h1
      constructor <;> linarith
    have hDinc : ∀ s s', T₀ ≤ s → s ≤ s' → D s' - D s ≤ η := fun s s' hs hss' => by
      have h1 := hT₃ s (hT₃0.trans hs)
      rw [Real.dist_eq, abs_lt, max_eq_left (hT₀0.trans hs)] at h1
      have := hDle s' (hT₀0.trans (hs.trans hss'))
      linarith
    have hDmono' : ∀ s s', 0 ≤ s → s ≤ s' → D s ≤ D s' := fun s s' hs hss' =>
      hDmono (mem_Ici.2 hs) (mem_Ici.2 (hs.trans hss')) hss'
    have hxb : ∀ s, T₀ ≤ s → a' - η ≤ x s ∧ x s ≤ A + η := fun s hs => by
      have h1 := le_wmax hτ (hT₀0.trans hs) hx (s := s) ⟨by linarith, le_rfl⟩
      have h2 := wmin_le hτ (hT₀0.trans hs) hx (s := s) ⟨by linarith, le_rfl⟩
      exact ⟨by linarith [(hV s hs).1], by linarith [hU' s hs]⟩
    obtain ⟨t₀, ht₀def⟩ : ∃ t₀, t₀ = T₀ + τ := ⟨_, rfl⟩
    have hwin := window_facts hτ (show 0 ≤ t₀ + τ by linarith) hx
    obtain ⟨_, ⟨ss, hssmem, rfl⟩, hsslt⟩ := exists_lt_of_csInf_lt hwin.1
      (lt_add_of_pos_right (wmin x τ (t₀ + τ)) hη)
    have hss1 : t₀ ≤ ss := by have := hssmem.1; linarith
    have hxss : x ss ≤ a' + 2 * η := by
      have := (hV (t₀ + τ) (by linarith)).2
      have h2 : x ss < wmin x τ (t₀ + τ) + η := hsslt
      linarith
    have hss0 : 0 ≤ ss := by linarith
    -- Lipschitz bound on `[ss, ss + ℓ]`
    have hlip : ∀ s ∈ Icc ss (ss + ℓ),
        x s ≤ x ss + a₁ * (osc + 2 * η) * (s - ss) + (D s - D ss) := by
      have hBd : ∀ s ∈ Ico ss (ss + ℓ), HasDerivWithinAt
          (fun s => x ss + a₁ * (osc + 2 * η) * (s - ss) + (D s - D ss))
          (a₁ * (osc + 2 * η) + ρ s) (Ici s) s := fun s hs => by
        have h1 : HasDerivWithinAt (fun s => x ss + a₁ * (osc + 2 * η) * (s - ss))
            (a₁ * (osc + 2 * η)) (Ici s) s := by
          simpa using ((((hasDerivAt_id s).sub_const ss).const_mul (a₁ * (osc + 2 * η))).const_add
            (x ss)).hasDerivWithinAt
        exact h1.add ((hDd s (hss0.trans hs.1)).sub_const _)
      refine image_le_of_deriv_right_le_deriv_boundary (a := ss) (b := ss + ℓ) (f := x) (f' := x')
        (hx.mono fun s hs => by simp only [mem_Ici]; linarith [hs.1])
        (fun s hs => hxd s (hss0.trans hs.1)) (by simp)
        (((continuous_const.add
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).add
          ((hD.mono fun s (hs : s ∈ Icc ss (ss + ℓ)) => (hss0.trans hs.1 : (0:ℝ) ≤ s)).sub
            continuousOn_const)) hBd (fun s hs => ?_)
      · have hs0 : 0 ≤ s := hss0.trans hs.1
        have h1 := hup s hs0
        have h2 := hxb (s - τ) (by linarith [hs.1])
        have h3 := hxb s (by linarith [hs.1])
        obtain ⟨ha1, ha2⟩ := ha s hs0
        have hd : x (s - τ) - x s ≤ osc + 2 * η := by rw [hoscdef]; linarith
        rcases le_or_gt 0 (x (s - τ) - x s) with h0 | h0
        · nlinarith [mul_le_mul_of_nonneg_right ha2 h0, mul_le_mul_of_nonneg_left hd ha₁0.le]
        · have : a s * (x (s - τ) - x s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h0.le
          have : 0 ≤ a₁ * (osc + 2 * η) := by positivity
          linarith
    obtain ⟨c₁, hc₁def⟩ : ∃ c₁, c₁ = a' + osc / 4 + 4 * η := ⟨_, rfl⟩
    have hc₁ : ∀ s ∈ Icc ss (ss + ℓ), x s ≤ c₁ := fun s hs => by
      have h1 := hlip s hs
      have h2 := hDinc ss s (by linarith) hs.1
      have h3 : a₁ * (osc + 2 * η) * (s - ss) ≤ (osc + 2 * η) / 4 := by
        have hsl : s - ss ≤ ℓ := by linarith [hs.2]
        have h5 : a₁ * (osc + 2 * η) * (s - ss) ≤ a₁ * (osc + 2 * η) * ℓ :=
          mul_le_mul_of_nonneg_left hsl (by positivity)
        have h6 : a₁ * (osc + 2 * η) * ℓ = (osc + 2 * η) / 4 := by
          rw [hℓdef]; field_simp
        linarith
      rw [hc₁def]
      linarith
    -- dip on `[ss + τ, ss + τ + ℓ]`
    obtain ⟨hgap1, hgap2, hgap3⟩ := arith_gap hosc hq hq1 hE hE1 hηdef
    have hAc : A + η - c₁ = 3 / 4 * osc - 3 * η := by rw [hc₁def, hoscdef]; ring
    have hh : 0 ≤ A + η - c₁ := by rw [hAc]; exact hgap1
    have hdip := le_exp_profile (x := x) (x' := x') (D := D) (d := ρ) (a := a)
      (s₁ := ss + τ) (s₂ := ss + τ + ℓ) (c := c₁) (h := A + η - c₁) (a₀ := a₀) ha₀.le hh
      (hx.mono fun s hs => by simp only [mem_Ici]; linarith [hs.1])
      (fun s hs => hxd s (by linarith [hs.1]))
      (hD.mono fun s hs => by simp only [mem_Ici]; linarith [hs.1])
      (fun s hs => hDd s (by linarith [hs.1]))
      (fun u hu v hv huv => hDmono' u v (by linarith [hu.1]) huv)
      (fun s hs => (ha s (by linarith [hs.1])).1)
      (fun s hs => by
        have hs0 : 0 ≤ s := by linarith [hs.1]
        have h1 := hup s hs0
        have h2 := hc₁ (s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have h3 : 0 ≤ a s := ha₀.le.trans (ha s hs0).1
        have h4 : a s * (x (s - τ) - x s) ≤ a s * (c₁ - x s) :=
          mul_le_mul_of_nonneg_left (by linarith) h3
        linarith)
      (by have := (hxb (ss + τ) (by linarith)).2; linarith)
      (ss + τ + ℓ) ⟨by linarith, le_rfl⟩
    have hdip' : x (ss + τ + ℓ) ≤ A + η - ((A + η - c₁) * q - η) := by
      have h1 := hDinc (ss + τ) (ss + τ + ℓ) (by linarith) (by linarith)
      have h2 : Real.exp (-a₀ * (ss + τ + ℓ - (ss + τ))) = 1 - q := by
        rw [hqdef]; ring_nf
      rw [h2] at hdip
      have h3 : c₁ + (A + η - c₁) * (1 - q) = A + η - (A + η - c₁) * q := by ring
      linarith
    -- slow rise on `[ss + τ + ℓ, ss + τ + ℓ + τ]`
    obtain ⟨g, hgdef⟩ : ∃ g, g = (A + η - c₁) * q - η := ⟨_, rfl⟩
    have hg : 0 ≤ g := by rw [hgdef, hAc]; exact hgap2
    obtain ⟨s₂, hs₂def⟩ : ∃ s₂, s₂ = ss + τ + ℓ := ⟨_, rfl⟩
    have hrise := le_rise_profile (x := x) (x' := x') (D := D) (d := ρ) (a := a)
      (s₂ := s₂) (s₃ := s₂ + τ) (c := A + η) (g := g) (a₁ := a₁) hg
      (hx.mono fun s hs => by simp only [mem_Ici]; linarith [hs.1])
      (fun s hs => hxd s (by linarith [hs.1]))
      (hD.mono fun s hs => by simp only [mem_Ici]; linarith [hs.1])
      (fun s hs => hDd s (by linarith [hs.1]))
      (fun u hu v hv huv => hDmono' u v (by linarith [hu.1]) huv)
      (fun s hs => ⟨ha₀.le.trans (ha s (by linarith [hs.1])).1, (ha s (by linarith [hs.1])).2⟩)
      (fun s hs => by
        have hs0 : 0 ≤ s := by linarith [hs.1]
        have h1 := hup s hs0
        have h2 := (hxb (s - τ) (by linarith [hs.1])).2
        have h3 : 0 ≤ a s := ha₀.le.trans (ha s hs0).1
        have h4 : a s * (x (s - τ) - x s) ≤ a s * (A + η - x s) :=
          mul_le_mul_of_nonneg_left (by linarith) h3
        linarith)
      (by rw [hs₂def, hgdef]; exact hdip')
    have hwmax : wmax x τ (s₂ + τ) ≤ A + 2 * η - g * E := by
      refine wmax_le hτ (by linarith) hx fun s hs => ?_
      have hs' : s ∈ Icc s₂ (s₂ + τ) := ⟨by linarith [hs.1], hs.2⟩
      have h1 := hrise s hs'
      have h2 := hDinc s₂ s (by linarith) hs'.1
      have h3 : E ≤ Real.exp (-a₁ * (s - s₂)) := by
        rw [hEdef]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (show s - s₂ ≤ τ by linarith [hs'.2]) ha₁0.le
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hg
      linarith
    have hlow := hU (s₂ + τ) (by linarith)
    -- `g E ≥ 26 η > 3 η`
    have hgE : 26 * η ≤ g * E := by rw [hgdef, hAc]; exact hgap3
    linarith
  have hA : a' = A := le_antisymm haA hAa
  rw [hA] at hVt
  refine ⟨A, tendsto_of_tendsto_of_tendsto_of_le_of_le' hVt hUt ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [max_eq_left ht]
    exact wmin_le hτ ht hx ⟨by linarith, le_rfl⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [max_eq_left ht]
    exact le_wmax hτ ht hx ⟨by linarith, le_rfl⟩

/-! ### Solutions: sign, bounds and the decaying quantity -/

section Solution

variable {γ μ κ τ : ℝ} {φ x : ℝ → ℝ}

/-- **Nonnegativity.** A solution from a nonnegative history stays nonnegative. -/
private theorem IsSolution.nonneg (hγ : 0 ≤ γ) (hτ : 0 < τ) (hx : IsSolution γ μ κ τ φ x)
    (hφ : ∀ s ∈ Icc (-τ) 0, 0 ≤ φ s) : ∀ t, -τ ≤ t → 0 ≤ x t := by
  set c : ℝ → ℝ := fun s => -(μ + κ * x (max s (-τ))) with hc
  have hcc : Continuous c := by
    have : Continuous fun s => x (max s (-τ)) :=
      hx.continuousOn.comp_continuous (continuous_id.max continuous_const)
        fun s => mem_Ici.2 (le_max_right s (-τ))
    exact (continuous_const.add (continuous_const.mul this)).neg
  have key : ∀ n : ℕ, ∀ t ∈ Icc (-τ) (n * τ), 0 ≤ x t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have ht0 : t ≤ 0 := by simpa using ht.2
      rw [hx.eqOn_history ⟨ht.1, ht0⟩]
      exact hφ t ⟨ht.1, ht0⟩
    | succ n ih =>
      intro t ht
      rcases le_or_gt t (n * τ) with h | h
      · exact ih t ⟨ht.1, h⟩
      have hn0 : (0 : ℝ) ≤ n * τ := by positivity
      have hstep := MathlibExt.Analysis.ODE.DiscreteDelay.nonneg_of_hasDerivWithinAt_eq_mul_add
        (u := x) (c := c) (t₀ := n * τ) (t₁ := (n + 1 : ℕ) * τ)
        (A := fun s => γ * x (s - τ) * Real.exp (-μ * τ - κ * ∫ v in (s - τ)..s, x v)) hcc
        (hx.continuousOn.mono fun s hs => by simp only [mem_Ici]; linarith [hs.1])
        (fun s hs => by
          have hs0 : 0 ≤ s := hn0.trans hs.1
          have := hx.hasDerivWithinAt s hs0
          convert this using 1
          simp only [hc, max_eq_left (show -τ ≤ s by linarith)]
          ring)
        (fun s hs => by
          have h1 : 0 ≤ x (s - τ) := ih (s - τ) ⟨by linarith [hs.1], by
            have := hs.2; push_cast at this; linarith⟩
          positivity)
        (ih _ ⟨by linarith, le_rfl⟩)
      exact hstep t ⟨h.le, ht.2⟩
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (t / τ)
  exact key n t ⟨ht, by rwa [div_le_iff₀ hτ] at hn⟩

/-- The window integral of a solution from a nonnegative history is nonnegative. -/
private theorem IsSolution.window_nonneg (hγ : 0 ≤ γ) (hτ : 0 < τ) (hx : IsSolution γ μ κ τ φ x)
    (hφ : ∀ s ∈ Icc (-τ) 0, 0 ≤ φ s) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ∫ v in (t - τ)..t, x v :=
  intervalIntegral.integral_nonneg (by linarith) fun v hv =>
    hx.nonneg hγ hτ hφ v (by linarith [hv.1])

/-- **An upper bound.** A solution from a nonnegative history below `B ≥ 0`, where
`γ e^{-μτ} - μ ≤ κ B`, stays below `B`. -/
private theorem IsSolution.le_of_le (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hx : IsSolution γ μ κ τ φ x)
    (hφ : ∀ s ∈ Icc (-τ) 0, 0 ≤ φ s) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : γ * Real.exp (-μ * τ) - μ ≤ κ * B) (hφB : ∀ s ∈ Icc (-τ) 0, φ s ≤ B) :
    ∀ t, -τ ≤ t → x t ≤ B := by
  have h := le_of_delay (t₀ := 0) (B := B) hτ (by simpa using hx.continuousOn)
    (fun s hs => hx.hasDerivWithinAt s hs) (fun s hs hdel hBs => ?_)
    (fun s hs => by
      rw [zero_sub] at hs
      rw [hx.eqOn_history hs]; exact hφB s hs)
  · intro t ht
    exact h t (by simpa using ht)
  have hnn := hx.nonneg hγ hτ hφ
  have hxs : 0 ≤ x s := hB0.trans hBs
  have hxd : 0 ≤ x (s - τ) := hnn _ (by linarith)
  have hI := hx.window_nonneg hγ hτ hφ hs
  have hκI : Real.exp (-μ * τ - κ * ∫ v in (s - τ)..s, x v) ≤ Real.exp (-μ * τ) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hκ hI])
  have hE := Real.exp_pos (-μ * τ - κ * ∫ v in (s - τ)..s, x v)
  have h1 : γ * x (s - τ) * Real.exp (-μ * τ - κ * ∫ v in (s - τ)..s, x v) ≤
      γ * x s * Real.exp (-μ * τ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hdel hγ) hκI hE.le (mul_nonneg hγ hxs)
  have h2 : x s * (γ * Real.exp (-μ * τ) - μ - κ * x s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hxs (by nlinarith [mul_le_mul_of_nonneg_left hBs hκ])
  nlinarith

/-- The quantity `Y = γ e^{-μτ - κ I} - μ - κ x` of a solution, where `I(t) = ∫_{t-τ}^t x`. -/
private noncomputable def drive (γ μ κ τ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ * Real.exp (-μ * τ - κ * (prim τ x t - prim τ x (t - τ))) - μ - κ * x t

/-- The equation in feedback form: `x' = (μ + κ x)(x(t - τ) - x) + Y x(t - τ)`. -/
private theorem IsSolution.eq_feedback (hτ : 0 < τ) (hx : IsSolution γ μ κ τ φ x) {t : ℝ}
    (ht : 0 ≤ t) :
    γ * x (t - τ) * Real.exp (-μ * τ - κ * ∫ v in (t - τ)..t, x v) - μ * x t - κ * x t ^ 2 =
      (μ + κ * x t) * (x (t - τ) - x t) + drive γ μ κ τ x t * x (t - τ) := by
  rw [window_eq hτ.le hx.continuousOn ht, drive]
  ring

/-- **The decay of `Y`.** Along a solution, `Y' = -κ x Y`. -/
private theorem IsSolution.hasDerivWithinAt_drive (hτ : 0 < τ) (hx : IsSolution γ μ κ τ φ x)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (drive γ μ κ τ x) (-κ * x t * drive γ μ κ τ x t) (Ici t) t := by
  have hP := hasDerivAt_prim hx.continuousOn t
  have hP' : HasDerivAt (fun s => prim τ x (s - τ)) (ext τ x (t - τ)) t := by
    have := HasDerivAt.comp (h₂ := prim τ x) (h := fun s : ℝ => s - τ) t
      (hasDerivAt_prim hx.continuousOn (t - τ)) ((hasDerivAt_id' t).sub_const τ)
    simpa only [Function.comp_def, mul_one] using this
  rw [ext_of_le (by linarith)] at hP
  rw [ext_of_le (by linarith)] at hP'
  have hE := (((hP.fun_sub hP').const_mul κ).const_sub (-μ * τ)).exp.const_mul γ
  have h := (hE.hasDerivWithinAt (s := Ici t)).sub_const μ |>.sub
    ((hx.hasDerivWithinAt t ht).const_mul κ)
  convert h using 1
  · rfl
  · rw [window_eq hτ.le hx.continuousOn ht, drive]
    ring

/-- **A conserved quantity.** Along a solution, `Y e^{κ P}` is constant on `[0, ∞)`, where `P` is
the primitive of the solution. -/
private theorem IsSolution.drive_mul_exp (hτ : 0 < τ) (hx : IsSolution γ μ κ τ φ x) {t : ℝ}
    (ht : 0 ≤ t) :
    drive γ μ κ τ x t * Real.exp (κ * prim τ x t) =
      drive γ μ κ τ x 0 * Real.exp (κ * prim τ x 0) := by
  have hPc := continuous_prim hx.continuousOn
  have hcont : ContinuousOn (fun s => drive γ μ κ τ x s * Real.exp (κ * prim τ x s)) (Icc 0 t) := by
    have hxc : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono fun s hs => by
      simp only [mem_Ici]; linarith [hs.1]
    have h1 : Continuous fun s => prim τ x s - prim τ x (s - τ) :=
      hPc.sub (hPc.comp (continuous_id.sub continuous_const))
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact ((continuous_const.mul
      ((continuous_const.sub (continuous_const.mul h1)).rexp)).continuousOn.sub
      continuousOn_const).sub (continuousOn_const.mul hxc)
  refine constant_of_has_deriv_right_zero hcont (fun s hs => ?_) t ⟨ht, le_rfl⟩
  have hs0 : 0 ≤ s := hs.1
  have hP := hasDerivAt_prim hx.continuousOn s
  rw [ext_of_le (by linarith)] at hP
  have h := (hx.hasDerivWithinAt_drive hτ hs0).mul
    ((hP.const_mul κ).exp.hasDerivWithinAt (s := Ici s))
  convert h using 1
  ring

/-- **The perturbation is integrable.** For a solution from a nonnegative history, with
`Λ = |Y(0)| e^{κ P(0)}`, the function `D(t) = (Λ / κ)(1 - e^{-κ P(t - τ)})` is continuous,
nondecreasing, zero at `0` and at most `Λ / κ`, and its derivative bounds `|Y(t) x(t - τ)|`. -/
private theorem IsSolution.drift (hγ : 0 ≤ γ) (hκ : 0 < κ) (hτ : 0 < τ)
    (hx : IsSolution γ μ κ τ φ x) (hφ : ∀ s ∈ Icc (-τ) 0, 0 ≤ φ s) :
    let Λ := |drive γ μ κ τ x 0| * Real.exp (κ * prim τ x 0)
    let D := fun t => Λ / κ * (1 - Real.exp (-κ * prim τ x (t - τ)))
    let ρ := fun t => Λ * (Real.exp (-κ * prim τ x (t - τ)) * ext τ x (t - τ))
    Continuous D ∧ (∀ t, HasDerivAt D (ρ t) t) ∧ Monotone D ∧ D 0 = 0 ∧ (∀ t, D t ≤ Λ / κ) ∧
      ∀ t, 0 ≤ t → |drive γ μ κ τ x t * x (t - τ)| ≤ ρ t := by
  intro Λ D ρ
  have hnn := hx.nonneg hγ hτ hφ
  have hPc := continuous_prim hx.continuousOn
  have hPm := monotone_prim hx.continuousOn hnn
  have hΛ : 0 ≤ Λ := by positivity
  have hd : ∀ t, HasDerivAt D (ρ t) t := fun t => by
    have h1 := HasDerivAt.comp (h₂ := prim τ x) (h := fun s : ℝ => s - τ) t
      (hasDerivAt_prim hx.continuousOn (t - τ)) ((hasDerivAt_id' t).sub_const τ)
    simp only [Function.comp_def, mul_one] at h1
    have h2 := (((h1.const_mul (-κ)).exp).const_sub 1).const_mul (Λ / κ)
    convert h2 using 1
    simp only [ρ]
    field_simp
  refine ⟨continuous_iff_continuousAt.2 fun t => (hd t).continuousAt, hd, fun u v huv => ?_, ?_,
    fun t => ?_, fun t ht => ?_⟩
  · have := hPm (show u - τ ≤ v - τ by linarith)
    have : Real.exp (-κ * prim τ x (v - τ)) ≤ Real.exp (-κ * prim τ x (u - τ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    simp only [D]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · simp [D, prim]
  · have := Real.exp_pos (-κ * prim τ x (t - τ))
    simp only [D]
    have : Λ / κ * (1 - Real.exp (-κ * prim τ x (t - τ))) ≤ Λ / κ * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · have hc := hx.drive_mul_exp hτ ht
    have hY : |drive γ μ κ τ x t| = Λ * Real.exp (-κ * prim τ x t) := by
      have h1 : |drive γ μ κ τ x t| * Real.exp (κ * prim τ x t) = Λ := by
        rw [← abs_of_pos (Real.exp_pos (κ * prim τ x t)), ← abs_mul, hc, abs_mul,
          abs_of_pos (Real.exp_pos _)]
      rw [← h1, mul_assoc, ← Real.exp_add]
      simp
    have hxd : 0 ≤ x (t - τ) := hnn _ (by linarith)
    rw [abs_mul, hY, abs_of_nonneg hxd]
    have h2 : Real.exp (-κ * prim τ x t) ≤ Real.exp (-κ * prim τ x (t - τ)) :=
      Real.exp_le_exp.2 (by nlinarith [hPm (show t - τ ≤ t by linarith)])
    simp only [ρ, ext_of_le (show -τ ≤ t - τ by linarith)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hxd) hΛ

end Solution

/-! ### Convergence and the limit -/

section Limit

variable {γ μ κ τ : ℝ} {φ x : ℝ → ℝ}

/-- A bound `B ≥ 0` above a nonnegative history with `γ e^{-μτ} - μ ≤ κ B`. -/
private theorem exists_bound (hκ : 0 < κ) (hφ : NonnegativeHistory τ φ) :
    ∃ B, 0 ≤ B ∧ γ * Real.exp (-μ * τ) - μ ≤ κ * B ∧ ∀ s ∈ Icc (-τ) 0, φ s ≤ B := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.image_of_continuousOn hφ.1).bddAbove
  refine ⟨max (max B₀ 0) ((γ * Real.exp (-μ * τ) - μ) / κ), le_max_of_le_left (le_max_right _ _),
    ?_, fun s hs => (hB₀ ⟨s, hs, rfl⟩).trans (le_max_of_le_left (le_max_left _ _))⟩
  have h := le_max_right (max B₀ 0) ((γ * Real.exp (-μ * τ) - μ) / κ)
  rw [div_le_iff₀ hκ] at h
  linarith

/-- **Convergence.** Every solution from a nonnegative history converges. -/
private theorem IsSolution.exists_tendsto (hγ : 0 ≤ γ) (hμ : 0 < μ) (hκ : 0 < κ) (hτ : 0 < τ)
    (hx : IsSolution γ μ κ τ φ x) (hφ : NonnegativeHistory τ φ) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  obtain ⟨B, hB0, hBκ, hφB⟩ := exists_bound hκ hφ
  have hle := hx.le_of_le hγ hκ.le hτ hφ.2 hB0 hBκ hφB
  have hnn := hx.nonneg hγ hτ hφ.2
  have hdr := hx.drift hγ hκ hτ hφ.2
  simp only at hdr
  obtain ⟨hDc, hDd, hDm, -, hDle, hρ⟩ := hdr
  refine tendsto_of_feedback (x' := fun s => γ * x (s - τ) *
      Real.exp (-μ * τ - κ * ∫ v in (s - τ)..s, x v) - μ * x s - κ * x s ^ 2)
    (a := fun s => μ + κ * x s) (a₀ := μ) (a₁ := μ + κ * B)
    (C := max B (|drive γ μ κ τ x 0| * Real.exp (κ * prim τ x 0) / κ)) hτ hμ hx.continuousOn
    (fun s hs => hx.hasDerivWithinAt s hs) (fun s hs => ⟨?_, ?_⟩) (fun s hs => ?_) (fun s hs => ?_)
    hDc.continuousOn (fun s _ => (hDd s).hasDerivWithinAt) (hDm.monotoneOn _)
    (fun s _ => (hDle s).trans (le_max_right _ _)) (fun s hs => ?_)
  · have := hnn s (by linarith)
    nlinarith
  · have := hle s (by linarith)
    nlinarith
  · have h1 := hx.eq_feedback hτ hs
    have h2 := (le_abs_self _).trans (hρ s hs)
    linarith
  · have h1 := hx.eq_feedback hτ hs
    have h2 := (neg_abs_le _).trans' (neg_le_neg (hρ s hs))
    linarith
  · rw [abs_of_nonneg (hnn s hs)]
    exact (hle s hs).trans (le_max_left _ _)

/-- The window integral of a convergent solution converges to `τ L`. -/
private theorem tendsto_window {L : ℝ} (hτ : 0 < τ) (hx : ContinuousOn x (Ici (-τ)))
    (hL : Tendsto x atTop (𝓝 L)) :
    Tendsto (fun t => ∫ v in (t - τ)..t, x v) atTop (𝓝 (τ * L)) := by
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := hL (ε / (2 * τ)) (by positivity)
  refine ⟨max T 0 + τ, fun t ht => ?_⟩
  have ht0 : 0 ≤ t - τ := by linarith [le_max_right T 0]
  have hii : IntervalIntegrable x MeasureTheory.volume (t - τ) t :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith)
      (hx.mono fun v hv => by simp only [mem_Ici]; linarith [hv.1])
  have heq : (∫ v in (t - τ)..t, x v) - τ * L = ∫ v in (t - τ)..t, (x v - L) := by
    rw [intervalIntegral.integral_sub hii intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [Real.dist_eq, heq]
  have hb : ∀ v ∈ uIoc (t - τ) t, ‖x v - L‖ ≤ ε / (2 * τ) := fun v hv => by
    rw [uIoc_of_le (by linarith)] at hv
    have := hT v (by linarith [hv.1, le_max_left T 0])
    rw [Real.dist_eq] at this
    exact this.le
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, show t - (t - τ) = τ by ring, abs_of_pos hτ] at this
  have h2 : ε / (2 * τ) * τ = ε / 2 := by field_simp
  linarith

/-- The quantity `Y` of a convergent solution converges. -/
private theorem IsSolution.tendsto_drive (hτ : 0 < τ) (hx : IsSolution γ μ κ τ φ x) {L : ℝ}
    (hL : Tendsto x atTop (𝓝 L)) :
    Tendsto (drive γ μ κ τ x) atTop
      (𝓝 (γ * Real.exp (-μ * τ - κ * τ * L) - μ - κ * L)) := by
  have hw := tendsto_window hτ hx.continuousOn hL
  have h := ((((hw.const_mul κ).const_sub (-μ * τ)).rexp).const_mul γ).sub_const μ |>.sub
    (hL.const_mul κ)
  rw [show -μ * τ - κ * (τ * L) = -μ * τ - κ * τ * L by ring] at h
  refine h.congr' (eventually_atTop.2 ⟨0, fun t ht => ?_⟩)
  rw [drive, window_eq hτ.le hx.continuousOn ht]

/-- Along a solution, `Y(t) = Y(0) e^{κ P(0)} e^{-κ P(t)}`. -/
private theorem IsSolution.drive_eq (hτ : 0 < τ) (hx : IsSolution γ μ κ τ φ x) {t : ℝ}
    (ht : 0 ≤ t) : drive γ μ κ τ x t =
      drive γ μ κ τ x 0 * Real.exp (κ * prim τ x 0) * Real.exp (-κ * prim τ x t) := by
  rw [← hx.drive_mul_exp hτ ht, mul_assoc, ← Real.exp_add]
  simp

/-- **The limit.** A positive limit of a solution from a nonnegative history is a positive
equilibrium. -/
private theorem IsSolution.isPositiveEquilibrium_of_tendsto (hκ : 0 < κ) (hτ : 0 < τ)
    (hx : IsSolution γ μ κ τ φ x) {L : ℝ}
    (hL : Tendsto x atTop (𝓝 L)) (hL0 : 0 < L) : IsPositiveEquilibrium γ μ κ τ L := by
  refine ⟨hL0, ?_⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hL.eventually (lt_mem_nhds (half_lt_self hL0)))
  set T := max T₀ 0
  have hT0 : 0 ≤ T := le_max_right _ _
  have hc := continuous_ext hx.continuousOn
  have hgrow : ∀ t, T ≤ t → prim τ x T + L / 2 * (t - T) ≤ prim τ x t := fun t ht => by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (a := -τ) (b := T) (c := t)
      (μ := MeasureTheory.volume) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    have h2 : ∫ v in T..t, L / 2 ≤ ∫ v in T..t, ext τ x v :=
      intervalIntegral.integral_mono_on ht intervalIntegrable_const (hc.intervalIntegrable _ _)
        fun v hv => by
          rw [ext_of_le (by linarith [hv.1])]
          exact (hT₀ v (le_trans (le_max_left _ _) hv.1)).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    simp only [prim]
    linarith
  have hP : Tendsto (prim τ x) atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨T, hgrow⟩) ?_
    refine tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (half_pos hL0) ?_)
    exact tendsto_atTop_atTop.2 fun b => ⟨b + T, fun t ht => by linarith⟩
  have hY0 : Tendsto (drive γ μ κ τ x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => Real.exp (-κ * prim τ x t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hP.const_mul_atTop_of_neg (neg_neg_of_pos hκ) |>.congr
        fun t => rfl)
    have h2 := h1.const_mul (drive γ μ κ τ x 0 * Real.exp (κ * prim τ x 0))
    rw [mul_zero] at h2
    exact h2.congr' (eventually_atTop.2 ⟨0, fun t ht => (hx.drive_eq hτ ht).symm⟩)
  have := tendsto_nhds_unique (hx.tendsto_drive hτ hL) hY0
  linarith

/-- **No extinction.** If `μ < γ e^{-μτ}`, a solution from a positive history does not converge to
`0`. -/
private theorem IsSolution.not_tendsto_zero (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hκ : 0 < κ) (hτ : 0 < τ)
    (hR : μ < γ * Real.exp (-μ * τ)) (hx : IsSolution γ μ κ τ φ x) (hφ : PositiveHistory τ φ)
    (hL : Tendsto x atTop (𝓝 0)) : False := by
  have hnn := hx.nonneg hγ hτ fun s hs => (hφ.2 s hs).le
  have hY := hx.tendsto_drive hτ hL
  simp only [mul_zero, sub_zero] at hY
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (hY.eventually (lt_mem_nhds (show 0 < γ * Real.exp (-μ * τ) - μ by linarith)))
  have hT0 : 0 ≤ max T₀ 0 := le_max_right _ _
  have hT := hT₀ (max T₀ 0) (le_max_left _ _)
  have hpos : ∀ t, 0 ≤ t → 0 < drive γ μ κ τ x t := fun t ht => by
    have h1 := hx.drive_mul_exp hτ ht
    have h2 := hx.drive_mul_exp hτ hT0
    have h3 : 0 < drive γ μ κ τ x (max T₀ 0) * Real.exp (κ * prim τ x (max T₀ 0)) :=
      mul_pos hT (Real.exp_pos _)
    rw [h2, ← h1] at h3
    by_contra hneg
    push Not at hneg
    nlinarith [Real.exp_pos (κ * prim τ x t)]
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : -τ ≤ 0))
    hφ.1
  have hm₀ : 0 < φ s₀ := hφ.2 s₀ hs₀
  have hlow := le_of_delay (x := fun t => -x t) (x' := fun t => -(γ * x (t - τ) *
      Real.exp (-μ * τ - κ * ∫ v in (t - τ)..t, x v) - μ * x t - κ * x t ^ 2))
    (t₀ := 0) (B := -φ s₀) hτ (by simpa using hx.continuousOn.neg)
    (fun s hs => (hx.hasDerivWithinAt s hs).neg) (fun s hs hdel _ => ?_) (fun s hs => ?_)
  · obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds hm₀))
    have h1 := hlow (max T₁ 0) (by linarith [le_max_right T₁ 0])
    have h2 := hT₁ (max T₁ 0) (le_max_left _ _)
    linarith
  · have h1 := hx.eq_feedback hτ hs
    have hxs := hnn s (by linarith)
    have hxd := hnn (s - τ) (by linarith)
    have h2 := hpos s hs
    have h3 : 0 ≤ (μ + κ * x s) * (x (s - τ) - x s) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith [mul_nonneg h2.le hxd]
  · rw [zero_sub] at hs
    rw [hx.eqOn_history hs]
    linarith [isMinOn_iff.1 hmin s hs]

/-- For `a, b ≥ 0`, `|e^{-a} - e^{-b}| ≤ |a - b|`. -/
private theorem abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : 1 - (b - a) ≤ Real.exp (-(b - a)) := Real.one_sub_le_exp_neg (b - a)
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), h2]
  have := Real.exp_pos (-a)
  nlinarith

/-- **A stability bound.** Near a positive equilibrium `c`, a solution from a nonnegative history
within `δ ≤ 1` of `c` stays within `δ (1 + (γτ + 1) e^{κτ(c + 1)})` of `c`. -/
private theorem IsSolution.abs_sub_le (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hκ : 0 < κ) (hτ : 0 < τ)
    (hx : IsSolution γ μ κ τ φ x) (hφ : ∀ s ∈ Icc (-τ) 0, 0 ≤ φ s) {c δ : ℝ}
    (hc : IsPositiveEquilibrium γ μ κ τ c) (hδ1 : δ ≤ 1)
    (hφc : ∀ s ∈ Icc (-τ) 0, |φ s - c| ≤ δ) :
    ∀ t, -τ ≤ t → |x t - c| ≤ δ * (1 + (γ * τ + 1) * Real.exp (κ * τ * (c + 1))) := by
  have hnn := hx.nonneg hγ hτ hφ
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hφc 0 ⟨by linarith, le_rfl⟩)
  have hdr := hx.drift hγ hκ hτ hφ
  simp only at hdr
  obtain ⟨hDc, hDd, hDm, hD0, hDle, hρ⟩ := hdr
  set Λ := |drive γ μ κ τ x 0| * Real.exp (κ * prim τ x 0) with hΛ
  set K := (γ * τ + 1) * Real.exp (κ * τ * (c + 1)) with hK
  have hK0 : 0 ≤ K := by positivity
  -- the drift is small
  have hP0 : prim τ x 0 = ∫ v in (-τ)..0, φ v := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (by linarith)] at hv
    rw [ext_of_le hv.1, hx.eqOn_history hv]
  have hφi : IntervalIntegrable φ MeasureTheory.volume (-τ) 0 := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2 ?_
    exact (hx.continuousOn.mono Icc_subset_Ici_self).integrableOn_Icc.congr_fun
      (fun v hv => hx.eqOn_history hv) measurableSet_Icc
  have hPc : |prim τ x 0 - τ * c| ≤ τ * δ := by
    have heq : prim τ x 0 - τ * c = ∫ v in (-τ)..0, (φ v - c) := by
      rw [hP0, intervalIntegral.integral_sub hφi intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [heq]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) (a := -τ) (b := 0)
      (f := fun v => φ v - c) fun v hv => by
        rw [uIoc_of_le (by linarith)] at hv
        exact hφc v ⟨hv.1.le, hv.2⟩
    rw [Real.norm_eq_abs, show (0 : ℝ) - -τ = τ by ring, abs_of_pos hτ] at this
    linarith
  have hP0nn : 0 ≤ prim τ x 0 := by
    rw [hP0]; exact intervalIntegral.integral_nonneg (by linarith) fun v hv => hφ v hv
  have hY0 : |drive γ μ κ τ x 0| ≤ κ * (γ * τ + 1) * δ := by
    have hprim : prim τ x (0 - τ) = 0 := by simp [prim]
    have hd : drive γ μ κ τ x 0 = γ * Real.exp (-μ * τ) *
        (Real.exp (-(κ * prim τ x 0)) - Real.exp (-(κ * (τ * c)))) - κ * (φ 0 - c) := by
      rw [drive, hprim, hx.eqOn_history ⟨by linarith, le_rfl⟩]
      have h1 := hc.2
      rw [show -μ * τ - κ * τ * c = -μ * τ + -(κ * (τ * c)) by ring, Real.exp_add] at h1
      rw [show -μ * τ - κ * (prim τ x 0 - 0) = -μ * τ + -(κ * prim τ x 0) by ring, Real.exp_add]
      linear_combination h1
    have hE := abs_exp_neg_sub_le (a := κ * prim τ x 0) (b := κ * (τ * c)) (by positivity)
      (by have := hc.1; positivity)
    rw [← mul_sub, abs_mul, abs_of_pos hκ] at hE
    have hEμ : Real.exp (-μ * τ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hφ0 := hφc 0 ⟨by linarith, le_rfl⟩
    rw [hd]
    calc |γ * Real.exp (-μ * τ) * (Real.exp (-(κ * prim τ x 0)) - Real.exp (-(κ * (τ * c)))) -
          κ * (φ 0 - c)|
        ≤ γ * Real.exp (-μ * τ) * |Real.exp (-(κ * prim τ x 0)) - Real.exp (-(κ * (τ * c)))| +
            κ * |φ 0 - c| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hγ, abs_of_pos (Real.exp_pos _),
            abs_of_pos hκ]
      _ ≤ γ * 1 * (κ * (τ * δ)) + κ * δ := by
          gcongr
          exact hE.trans (mul_le_mul_of_nonneg_left hPc hκ.le)
      _ = κ * (γ * τ + 1) * δ := by ring
  have hexp : Real.exp (κ * prim τ x 0) ≤ Real.exp (κ * τ * (c + 1)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 := (abs_le.1 hPc).2
    have h2 : prim τ x 0 ≤ τ * (c + 1) := by nlinarith
    have := mul_le_mul_of_nonneg_left h2 hκ.le
    linarith
  have hΛκ : Λ / κ ≤ δ * K := by
    rw [div_le_iff₀ hκ, hΛ, hK]
    calc |drive γ μ κ τ x 0| * Real.exp (κ * prim τ x 0)
        ≤ κ * (γ * τ + 1) * δ * Real.exp (κ * τ * (c + 1)) :=
          mul_le_mul hY0 hexp (Real.exp_pos _).le (by positivity)
      _ = δ * ((γ * τ + 1) * Real.exp (κ * τ * (c + 1))) * κ := by ring
  have hDnn : ∀ s, 0 ≤ s → 0 ≤ (fun t => Λ / κ * (1 - Real.exp (-κ * prim τ x (t - τ)))) s :=
    fun s hs => hD0 ▸ hDm hs
  -- the envelopes
  have hup := le_add_of_delay (x := x) (t₀ := 0) (B := c + δ) hτ (by simpa using hx.continuousOn)
    (fun s hs => hx.hasDerivWithinAt s hs) hDc.continuousOn (fun s _ => (hDd s).hasDerivWithinAt)
    (hDm.monotoneOn _) hDnn (fun s hs hdel _ => by
      have h1 := hx.eq_feedback hτ hs
      have h2 := (le_abs_self _).trans (hρ s hs)
      have h3 : (μ + κ * x s) * (x (s - τ) - x s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by have := hnn s (by linarith); positivity) (by linarith)
      linarith)
    (fun s hs => by
      rw [zero_sub] at hs
      rw [hx.eqOn_history hs]
      linarith [(abs_le.1 (hφc s hs)).2])
  have hlo := le_add_of_delay (x := fun t => -x t) (t₀ := 0) (B := -(c - δ)) hτ
    (by simpa using hx.continuousOn.neg)
    (fun s hs => (hx.hasDerivWithinAt s hs).neg) hDc.continuousOn
    (fun s _ => (hDd s).hasDerivWithinAt) (hDm.monotoneOn _) hDnn (fun s hs hdel _ => by
      have h1 := hx.eq_feedback hτ hs
      have h2 := (neg_abs_le _).trans' (neg_le_neg (hρ s hs))
      have h3 : 0 ≤ (μ + κ * x s) * (x (s - τ) - x s) :=
        mul_nonneg (by have := hnn s (by linarith); positivity) (by linarith)
      linarith)
    (fun s hs => by
      rw [zero_sub] at hs
      rw [hx.eqOn_history hs]
      linarith [(abs_le.1 (hφc s hs)).1])
  intro t ht
  rcases le_or_gt t 0 with h | h
  · rw [hx.eqOn_history ⟨ht, h⟩]
    have := hφc t ⟨ht, h⟩
    nlinarith
  · have h1 := hup t h.le
    have h2 := hlo t h.le
    have h3 := hDle t
    rw [abs_le]
    constructor <;> nlinarith

end Limit

/-! ### Existence and positivity -/

/-- Clamping to `[0, M]`: the value of `Set.projIcc 0 M`, defined for every `M`. -/
private noncomputable def clamp (M v : ℝ) : ℝ := max 0 (min M v)

private theorem clamp_eq {M : ℝ} (hM : 0 ≤ M) (v : ℝ) : clamp M v = Set.projIcc 0 M hM v :=
  (Set.coe_projIcc 0 M hM v).symm

private theorem lipschitzWith_clamp {M : ℝ} (hM : 0 ≤ M) : LipschitzWith 1 (clamp M) := by
  have h := (LipschitzWith.subtype_val (Icc (0 : ℝ) M)).comp (LipschitzWith.projIcc hM)
  rw [one_mul] at h
  convert h using 1
  funext v
  exact clamp_eq hM v

private theorem clamp_mem {M : ℝ} (hM : 0 ≤ M) (v : ℝ) : clamp M v ∈ Icc 0 M := by
  rw [clamp_eq hM]
  exact Subtype.prop _

private theorem clamp_of_mem {M v : ℝ} (hv : v ∈ Icc 0 M) : clamp M v = v := by
  rw [clamp_eq (hv.1.trans hv.2), Set.projIcc_of_mem _ hv]

private theorem clamp_of_nonpos {M v : ℝ} (hM : 0 ≤ M) (hv : v ≤ 0) : clamp M v = 0 := by
  rw [clamp_eq hM, Set.projIcc_of_le_left hM hv]

private theorem clamp_of_ge {M v : ℝ} (hM : 0 ≤ M) (hv : M ≤ v) : clamp M v = M := by
  rw [clamp_eq hM, Set.projIcc_of_right_le hM hv]

/-- The equation truncated to `[0, M]`, in the state `(x, J)` with `J' = x`, and the window
integral replaced by `J(t) - J(t - τ)`. -/
private noncomputable def truncField (γ μ κ τ M : ℝ) (_t : ℝ) (y : ℝ × ℝ) (w : Fin 1 → ℝ × ℝ) :
    ℝ × ℝ :=
  (γ * clamp M (w 0).1 * Real.exp (-μ * τ - κ * clamp (τ * M) (y.2 - (w 0).2)) -
      μ * clamp M y.1 - κ * clamp M y.1 ^ 2, clamp M y.1)

/-- The truncated field is globally Lipschitz. -/
private theorem exists_lipschitz_truncField (γ μ κ τ M : ℝ) (hτ : 0 ≤ τ) (hM : 0 ≤ M) :
    ∃ K : NNReal, ∀ t, LipschitzWith K fun q : (ℝ × ℝ) × (Fin 1 → ℝ × ℝ) =>
      truncField γ μ κ τ M t q.1 q.2 := by
  set P : (ℝ × ℝ) × (Fin 1 → ℝ × ℝ) → ℝ × ℝ × ℝ := fun q =>
    (clamp M (q.2 0).1, clamp (τ * M) (q.1.2 - (q.2 0).2), clamp M q.1.1) with hP
  set G : ℝ × ℝ × ℝ → ℝ × ℝ := fun p =>
    (γ * p.1 * Real.exp (-μ * τ - κ * p.2.1) - μ * p.2.2 - κ * p.2.2 ^ 2, p.2.2) with hG
  have hGc : ContDiff ℝ 1 G := by
    simp only [hG]
    fun_prop
  set box : Set (ℝ × ℝ × ℝ) := Icc 0 M ×ˢ Icc 0 (τ * M) ×ˢ Icc 0 M
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨KG, hKG⟩ :=
    (hGc.locallyLipschitz.locallyLipschitzOn (s := box)).exists_lipschitzOnWith_of_compact hbox
  have hPL : ∃ KP, LipschitzWith KP P := by
    have hw : LipschitzWith 1 fun q : (ℝ × ℝ) × (Fin 1 → ℝ × ℝ) => q.2 0 := by
      have := (LipschitzWith.eval (α := fun _ : Fin 1 => ℝ × ℝ) 0).comp
        (LipschitzWith.prod_snd (α := ℝ × ℝ) (β := Fin 1 → ℝ × ℝ))
      simpa [Function.comp_def] using this
    have hw1 : LipschitzWith 1 fun q : (ℝ × ℝ) × (Fin 1 → ℝ × ℝ) => (q.2 0).1 := by
      simpa [Function.comp_def] using LipschitzWith.prod_fst.comp hw
    have hw2 : LipschitzWith 1 fun q : (ℝ × ℝ) × (Fin 1 → ℝ × ℝ) => (q.2 0).2 := by
      simpa [Function.comp_def] using LipschitzWith.prod_snd.comp hw
    have hy1 : LipschitzWith 1 fun q : (ℝ × ℝ) × (Fin 1 → ℝ × ℝ) => q.1.1 := by
      simpa [Function.comp_def] using LipschitzWith.prod_fst.comp
        (LipschitzWith.prod_fst (α := ℝ × ℝ) (β := Fin 1 → ℝ × ℝ))
    have hy2 : LipschitzWith 1 fun q : (ℝ × ℝ) × (Fin 1 → ℝ × ℝ) => q.1.2 := by
      simpa [Function.comp_def] using LipschitzWith.prod_snd.comp
        (LipschitzWith.prod_fst (α := ℝ × ℝ) (β := Fin 1 → ℝ × ℝ))
    have hc1 := (lipschitzWith_clamp hM).comp hw1
    have hc2 := (lipschitzWith_clamp (mul_nonneg hτ hM)).comp (hy2.sub hw2)
    have hc3 := (lipschitzWith_clamp hM).comp hy1
    exact ⟨_, hc1.prodMk (hc2.prodMk hc3)⟩
  obtain ⟨KP, hKP⟩ := hPL
  refine ⟨KG * KP, fun t => ?_⟩
  have hmaps : MapsTo P univ box := fun q _ =>
    ⟨clamp_mem hM _, clamp_mem (mul_nonneg hτ hM) _, clamp_mem hM _⟩
  have := hKG.comp (hKP.lipschitzOnWith (s := univ)) hmaps
  rw [lipschitzOnWith_univ] at this
  exact this

section Existence

variable {γ μ κ τ : ℝ} {φ x : ℝ → ℝ}

/-- **Existence.** Every nonnegative history has a solution. -/
private theorem exists_isSolution (hγ : 0 ≤ γ) (hκ : 0 < κ) (hτ : 0 < τ)
    (hφ : NonnegativeHistory τ φ) : ∃ x, IsSolution γ μ κ τ φ x := by
  obtain ⟨M, hM0, hMκ, hφM⟩ := exists_bound (γ := γ) (μ := μ) hκ hφ
  set φc : ℝ → ℝ := fun v => φ (max (min v 0) (-τ)) with hφcdef
  have hφcc : Continuous φc := hφ.1.comp_continuous
    ((continuous_id.min continuous_const).max continuous_const)
    fun v => ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  have hφcφ : ∀ v ∈ Icc (-τ) 0, φc v = φ v := fun v hv => by
    simp [hφcdef, min_eq_left hv.2, max_eq_left hv.1]
  set ψ : ℝ → ℝ × ℝ := fun s => (φ s, ∫ v in (-τ)..s, φc v) with hψ
  have hψc : ContinuousOn ψ (Icc (-τ) 0) :=
    hφ.1.prodMk (continuous_iff_continuousAt.2 fun s =>
      (hφcc.integral_hasStrictDerivAt (-τ) s).hasDerivAt.continuousAt).continuousOn
  obtain ⟨K, hK⟩ := exists_lipschitz_truncField γ μ κ τ M hτ.le hM0
  have hfc : Continuous fun q : ℝ × (ℝ × ℝ) × (Fin 1 → ℝ × ℝ) =>
      truncField γ μ κ τ M q.1 q.2.1 q.2.2 := (hK 0).continuous.comp continuous_snd
  obtain ⟨y, hyc, hy⟩ := MathlibExt.Analysis.ODE.DiscreteDelay.exists_isDelaySolution hτ.le
    (fun _ => ⟨hτ.le, le_rfl⟩) hfc hK hψc
  set y₁ : ℝ → ℝ := fun t => (y t).1 with hy₁
  set y₂ : ℝ → ℝ := fun t => (y t).2 with hy₂
  have hy₁c : Continuous y₁ := hyc.fst
  have hy₂c : Continuous y₂ := hyc.snd
  have hd₁ : ∀ t, 0 ≤ t → HasDerivWithinAt y₁ (γ * clamp M (y₁ (t - τ)) *
      Real.exp (-μ * τ - κ * clamp (τ * M) (y₂ t - y₂ (t - τ))) - μ * clamp M (y₁ t) -
        κ * clamp M (y₁ t) ^ 2) (Ici t) t := fun t ht => by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t
      (hy.hasDerivWithinAt t ht)
    simpa [Function.comp_def, truncField] using h
  have hd₂ : ∀ t, 0 ≤ t → HasDerivWithinAt y₂ (clamp M (y₁ t)) (Ici t) t := fun t ht => by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t
      (hy.hasDerivWithinAt t ht)
    simpa [Function.comp_def, truncField] using h
  have hhist : ∀ s ∈ Icc (-τ) 0, y₁ s = φ s ∧ y₂ s = ∫ v in (-τ)..s, φc v := fun s hs => by
    have h := hy.eqOn_history hs
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hlow : ∀ s, -τ ≤ s → 0 ≤ y₁ s := by
    have h := le_of_delay (x := fun t => -y₁ t) (x' := fun t => -(γ * clamp M (y₁ (t - τ)) *
        Real.exp (-μ * τ - κ * clamp (τ * M) (y₂ t - y₂ (t - τ))) - μ * clamp M (y₁ t) -
          κ * clamp M (y₁ t) ^ 2)) (t₀ := 0) (B := 0) hτ (by simpa using hy₁c.neg.continuousOn)
      (fun s hs => (hd₁ s hs).neg) (fun s hs _ hBs => ?_) (fun s hs => ?_)
    · intro s hs
      exact neg_nonpos.1 (h s (by simpa using hs))
    · rw [clamp_of_nonpos (v := y₁ s) hM0 (by linarith)]
      have := (clamp_mem hM0 (y₁ (s - τ))).1
      have := Real.exp_pos (-μ * τ - κ * clamp (τ * M) (y₂ s - y₂ (s - τ)))
      have : 0 ≤ γ * clamp M (y₁ (s - τ)) *
          Real.exp (-μ * τ - κ * clamp (τ * M) (y₂ s - y₂ (s - τ))) := by positivity
      simp only [mul_zero, zero_pow two_ne_zero, sub_zero]
      linarith
    · rw [zero_sub] at hs
      rw [(hhist s hs).1]
      linarith [hφ.2 s hs]
  have hup : ∀ s, -τ ≤ s → y₁ s ≤ M := by
    have h := le_of_delay (x := y₁) (t₀ := 0) (B := M) hτ (by simpa using hy₁c.continuousOn)
      (fun s hs => hd₁ s hs) (fun s hs hdel hBs => ?_) (fun s hs => ?_)
    · intro s hs
      exact h s (by simpa using hs)
    · rw [clamp_of_ge hM0 hBs]
      have h1 := (clamp_mem hM0 (y₁ (s - τ))).2
      have h1' := (clamp_mem hM0 (y₁ (s - τ))).1
      have h2 := (clamp_mem (mul_nonneg hτ.le hM0) (y₂ s - y₂ (s - τ))).1
      have hE : Real.exp (-μ * τ - κ * clamp (τ * M) (y₂ s - y₂ (s - τ))) ≤ Real.exp (-μ * τ) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hE0 := Real.exp_pos (-μ * τ - κ * clamp (τ * M) (y₂ s - y₂ (s - τ)))
      have h3 : γ * clamp M (y₁ (s - τ)) *
          Real.exp (-μ * τ - κ * clamp (τ * M) (y₂ s - y₂ (s - τ))) ≤ γ * M * Real.exp (-μ * τ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hγ) hE hE0.le (mul_nonneg hγ hM0)
      nlinarith
    · rw [zero_sub] at hs
      rw [(hhist s hs).1]
      exact hφM s hs
  have hmid : ∀ s ∈ Icc (-τ) 0, y₂ s = prim τ y₁ s := fun s hs => by
    rw [(hhist s hs).2, prim]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hs.1] at hv
    have hv0 : v ∈ Icc (-τ) 0 := ⟨hv.1, hv.2.trans hs.2⟩
    rw [ext_of_le hv.1, hφcφ v hv0, (hhist v hv0).1]
  have hprim : ∀ s, -τ ≤ s → y₂ s = prim τ y₁ s := by
    intro s hs
    rcases le_or_gt s 0 with h | h
    · exact hmid s ⟨hs, h⟩
    · refine eq_of_has_deriv_right_eq (a := 0) (b := s) (f' := fun t => y₁ t)
        (fun t ht => ?_) (fun t ht => ?_) hy₂c.continuousOn
        (continuous_prim hy₁c.continuousOn).continuousOn (hmid 0 ⟨by linarith, le_rfl⟩) s
        ⟨h.le, le_rfl⟩
      · have := hd₂ t ht.1
        rwa [clamp_of_mem ⟨hlow t (by linarith [ht.1]), hup t (by linarith [ht.1])⟩] at this
      · have := (hasDerivAt_prim (τ := τ) hy₁c.continuousOn t).hasDerivWithinAt (s := Ici t)
        rwa [ext_of_le (by linarith [ht.1])] at this
  have hwin : ∀ t, 0 ≤ t →
      clamp (τ * M) (y₂ t - y₂ (t - τ)) = ∫ v in (t - τ)..t, y₁ v := fun t ht => by
    rw [hprim t (by linarith), hprim (t - τ) (by linarith),
      ← window_eq hτ.le hy₁c.continuousOn ht]
    refine clamp_of_mem ⟨intervalIntegral.integral_nonneg (by linarith) fun v hv =>
      hlow v (by linarith [hv.1]), ?_⟩
    have := intervalIntegral.integral_mono_on (a := t - τ) (b := t) (μ := MeasureTheory.volume)
      (by linarith)
      (hy₁c.intervalIntegrable _ _) intervalIntegrable_const fun v hv => hup v (by linarith [hv.1])
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  refine ⟨y₁, ⟨fun s hs => (hhist s hs).1, hy₁c.continuousOn, fun t ht => ?_⟩⟩
  have h := hd₁ t ht
  rw [hwin t ht, clamp_of_mem ⟨hlow (t - τ) (by linarith), hup (t - τ) (by linarith)⟩,
    clamp_of_mem ⟨hlow t (by linarith), hup t (by linarith)⟩] at h
  exact h

/-- **Positivity.** A solution from a positive history stays positive. -/
private theorem IsSolution.pos (hγ : 0 ≤ γ) (hκ : 0 < κ) (hτ : 0 < τ)
    (hx : IsSolution γ μ κ τ φ x) (hφ : PositiveHistory τ φ) : ∀ t, -τ ≤ t → 0 < x t := by
  have hφ' : NonnegativeHistory τ φ := ⟨hφ.1, fun s hs => (hφ.2 s hs).le⟩
  obtain ⟨B, hB0, hBκ, hφB⟩ := exists_bound (γ := γ) (μ := μ) hκ hφ'
  have hle := hx.le_of_le hγ hκ.le hτ hφ'.2 hB0 hBκ hφB
  have hnn := hx.nonneg hγ hτ hφ'.2
  intro t ht
  rcases le_or_gt t 0 with h | h
  · rw [hx.eqOn_history ⟨ht, h⟩]
    exact hφ.2 t ⟨ht, h⟩
  have hx0 : 0 < x 0 := by
    rw [hx.eqOn_history ⟨by linarith, le_rfl⟩]
    exact hφ.2 0 ⟨by linarith, le_rfl⟩
  have hv := MathlibExt.Analysis.ODE.DiscreteDelay.nonneg_of_hasDerivWithinAt_eq_mul_add
    (u := fun s => x s - x 0 * Real.exp (-(μ + κ * B) * s)) (c := fun _ => -(μ + κ * B))
    (A := fun s => γ * x (s - τ) * Real.exp (-μ * τ - κ * ∫ v in (s - τ)..s, x v) +
      κ * x s * (B - x s)) (t₀ := 0) (t₁ := t) continuous_const
    ((hx.continuousOn.mono fun s hs => by simp only [mem_Ici]; linarith [hs.1]).sub
      (by fun_prop))
    (fun s hs => by
      have h1 := (hx.hasDerivWithinAt s hs.1).fun_sub
        ((((hasDerivAt_id' s).const_mul (-(μ + κ * B))).exp.const_mul (x 0)).hasDerivWithinAt
          (s := Ici s))
      convert h1 using 1
      ring)
    (fun s hs => by
      have h1 := hnn (s - τ) (by linarith [hs.1])
      have h2 := hnn s (by linarith [hs.1])
      have h3 := hle s (by linarith [hs.1])
      exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg hκ.le h2) (by linarith)))
    (by simp)
  have h1 := hv t ⟨h.le, le_rfl⟩
  have h2 := Real.exp_pos (-(μ + κ * B) * t)
  have h3 := mul_pos hx0 h2
  linarith

end Existence

/-! ### Equilibria and the threshold -/

section Equilibrium

variable {γ μ κ τ : ℝ}

/-- The recruitment balance `c ↦ γ e^{-μτ - κτc} - μ - κc`, whose positive zeros are the positive
equilibria. -/
private noncomputable def balance (γ μ κ τ c : ℝ) : ℝ :=
  γ * Real.exp (-μ * τ - κ * τ * c) - μ - κ * c

private theorem balance_strictAnti (hγ : 0 ≤ γ) (hκ : 0 < κ) (hτ : 0 < τ) :
    StrictAnti (balance γ μ κ τ) := by
  intro a b hab
  have h1 : Real.exp (-μ * τ - κ * τ * b) ≤ Real.exp (-μ * τ - κ * τ * a) :=
    Real.exp_le_exp.2 (by nlinarith [mul_pos hκ hτ])
  simp only [balance]
  nlinarith [mul_le_mul_of_nonneg_left h1 hγ]

private theorem one_lt_reproductionNumber_iff (hμ : 0 < μ) :
    1 < reproductionNumber γ μ τ ↔ μ < γ * Real.exp (-μ * τ) := by
  rw [reproductionNumber, one_lt_div hμ]

/-- **Positive equilibria.** A positive equilibrium exists exactly when `R₀ > 1`. -/
private theorem exists_isPositiveEquilibrium_iff (hγ : 0 < γ) (hμ : 0 < μ) (hκ : 0 < κ)
    (hτ : 0 < τ) : (∃ c, IsPositiveEquilibrium γ μ κ τ c) ↔ 1 < reproductionNumber γ μ τ := by
  rw [one_lt_reproductionNumber_iff hμ]
  constructor
  · rintro ⟨c, hc0, hc⟩
    have h := balance_strictAnti (μ := μ) hγ.le hκ hτ hc0
    simp only [balance, mul_zero, sub_zero] at h
    linarith
  · intro h
    have hcont : Continuous (balance γ μ κ τ) := by
      unfold balance
      fun_prop
    have hc₁ : 0 < γ * Real.exp (-μ * τ) / κ := by positivity
    have hb0 : 0 < balance γ μ κ τ 0 := by
      simp only [balance, mul_zero, sub_zero]
      linarith
    have hb1 : balance γ μ κ τ (γ * Real.exp (-μ * τ) / κ) < 0 := by
      have h1 : Real.exp (-μ * τ - κ * τ * (γ * Real.exp (-μ * τ) / κ)) ≤ Real.exp (-μ * τ) :=
        Real.exp_le_exp.2 (by nlinarith [mul_pos (mul_pos hκ hτ) hc₁])
      have h2 : κ * (γ * Real.exp (-μ * τ) / κ) = γ * Real.exp (-μ * τ) := by field_simp
      simp only [balance]
      nlinarith [mul_le_mul_of_nonneg_left h1 hγ.le]
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Ioo' hc₁.le hcont.continuousOn ⟨hb1, hb0⟩
    refine ⟨c, hc.1, ?_⟩
    simp only [balance] at hcz
    linarith

/-- **Uniqueness.** There is at most one positive equilibrium. -/
private theorem IsPositiveEquilibrium.eq (hγ : 0 ≤ γ) (hκ : 0 < κ) (hτ : 0 < τ) {c d : ℝ}
    (hc : IsPositiveEquilibrium γ μ κ τ c) (hd : IsPositiveEquilibrium γ μ κ τ d) : d = c :=
  (balance_strictAnti (μ := μ) hγ hκ hτ).injective (by simp only [balance]; linarith [hc.2, hd.2])

end Equilibrium

/-- **Global threshold dynamics.** Positive birth, mortality, competition and maturation
parameters give global positive solutions for continuous positive histories. A positive
equilibrium exists exactly when `R₀ > 1`; then it is unique and globally asymptotically stable
for strictly positive histories. At `R₀ ≤ 1`, every solution from a nonnegative history tends
to zero, including the critical case; at `R₀ < 1`, zero is globally asymptotically stable
for nonnegative histories.

Every solution from a strictly positive history converges to a constant, excluding sustained
oscillations without asserting monotonicity. Increasing the delay strictly decreases `R₀`;
`τ ≥ log (γ / μ) / μ` is exactly the extinction regime.

Source: Lin, Hsu and Wolkowicz (2021), "Population Growth and Competition Models with Decay
and Competition Consistent Delay", Sections 2–3 (Lemma 1, Theorems 1–2, Corollary 1),
https://doi.org/10.48550/arXiv.2106.08205. Nonnegative histories include the boundary histories
in the extinction claim; stability uses the complete continuous history, and the solution
predicate uses a right derivative at zero. -/
theorem global_threshold_dynamics (γ μ κ τ : ℝ)
    (hγ : 0 < γ) (hμ : 0 < μ) (hκ : 0 < κ) (hτ : 0 < τ) :
    (∀ φ : ℝ → ℝ, PositiveHistory τ φ →
      ∃ x : ℝ → ℝ, IsSolution γ μ κ τ φ x ∧ ∀ t, -τ ≤ t → 0 < x t) ∧
    ((∃ c : ℝ, IsPositiveEquilibrium γ μ κ τ c) ↔
      1 < reproductionNumber γ μ τ) ∧
    (reproductionNumber γ μ τ ≤ 1 → ∀ φ x : ℝ → ℝ,
      NonnegativeHistory τ φ → IsSolution γ μ κ τ φ x → Tendsto x atTop (𝓝 0)) ∧
    (reproductionNumber γ μ τ < 1 →
      GloballyAsymptoticallyStable γ μ κ τ 0 (NonnegativeHistory τ)) ∧
    (1 < reproductionNumber γ μ τ → ∃ c : ℝ,
      IsPositiveEquilibrium γ μ κ τ c ∧
      (∀ d : ℝ, IsPositiveEquilibrium γ μ κ τ d → d = c) ∧
      GloballyAsymptoticallyStable γ μ κ τ c (PositiveHistory τ)) ∧
    (∀ φ x : ℝ → ℝ, PositiveHistory τ φ → IsSolution γ μ κ τ φ x →
      ∃ c : ℝ, 0 ≤ c ∧ Tendsto x atTop (𝓝 c)) ∧
    (∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ < τ₂ →
      reproductionNumber γ μ τ₂ < reproductionNumber γ μ τ₁) ∧
    (reproductionNumber γ μ τ ≤ 1 ↔ extinctionDelay γ μ ≤ τ) := by
  have hR := one_lt_reproductionNumber_iff (γ := γ) (τ := τ) hμ
  have hP3 : reproductionNumber γ μ τ ≤ 1 → ∀ φ x : ℝ → ℝ, NonnegativeHistory τ φ →
      IsSolution γ μ κ τ φ x → Tendsto x atTop (𝓝 0) := by
    intro hR1 φ x hφ hx
    obtain ⟨L, hL⟩ := hx.exists_tendsto hγ.le hμ hκ hτ hφ
    have hL0 : 0 ≤ L := ge_of_tendsto hL (eventually_atTop.2
      ⟨0, fun t ht => hx.nonneg hγ.le hτ hφ.2 t (by linarith)⟩)
    rcases hL0.lt_or_eq with h | h
    · exact absurd ((exists_isPositiveEquilibrium_iff hγ hμ hκ hτ).1
        ⟨L, hx.isPositiveEquilibrium_of_tendsto hκ hτ hL h⟩) (not_lt.2 hR1)
    · rw [← h] at hL
      exact hL
  refine ⟨fun φ hφ => ?_, exists_isPositiveEquilibrium_iff hγ hμ hκ hτ, hP3,
    fun hR1 => ⟨fun ε hε => ?_, fun φ x hφ hx => hP3 hR1.le φ x hφ hx⟩, fun hR1 => ?_,
    fun φ x hφ hx => ?_, fun τ₁ τ₂ h₁ h₁₂ => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_isSolution (μ := μ) hγ.le hκ hτ ⟨hφ.1, fun s hs => (hφ.2 s hs).le⟩
    exact ⟨x, hx, hx.pos hγ.le hκ hτ hφ⟩
  · refine ⟨ε, hε, fun φ x hφ hx hφδ t ht => ?_⟩
    have hR1' : γ * Real.exp (-μ * τ) < μ := by
      rw [reproductionNumber, div_lt_one hμ] at hR1
      exact hR1
    have hle := hx.le_of_le hγ.le hκ.le hτ hφ.2 hε.le (by nlinarith) fun s hs => by
      have := hφδ s hs
      rw [sub_zero, abs_le] at this
      exact this.2
    have hnn := hx.nonneg hγ.le hτ hφ.2
    rw [sub_zero, abs_le]
    exact ⟨by linarith [hnn t ht], hle t ht⟩
  · obtain ⟨c, hc⟩ := (exists_isPositiveEquilibrium_iff hγ hμ hκ hτ).2 hR1
    refine ⟨c, hc, fun d hd => hc.eq hγ.le hκ hτ hd, fun ε hε => ?_, fun φ x hφ hx => ?_⟩
    · set K := (γ * τ + 1) * Real.exp (κ * τ * (c + 1)) with hK
      have hK0 : 0 ≤ K := by positivity
      refine ⟨min 1 (ε / (1 + K)), lt_min one_pos (by positivity), fun φ x hφ hx hφδ t ht => ?_⟩
      have h := hx.abs_sub_le hγ.le hμ.le hκ hτ (fun s hs => (hφ.2 s hs).le) hc (min_le_left _ _)
        hφδ t ht
      have h2 : min 1 (ε / (1 + K)) * (1 + K) ≤ ε := by
        have := min_le_right 1 (ε / (1 + K))
        rw [le_div_iff₀ (by positivity)] at this
        exact this
      rw [← hK] at h
      linarith
    · have hφ' : NonnegativeHistory τ φ := ⟨hφ.1, fun s hs => (hφ.2 s hs).le⟩
      obtain ⟨L, hL⟩ := hx.exists_tendsto hγ.le hμ hκ hτ hφ'
      have hL0 : 0 ≤ L := ge_of_tendsto hL (eventually_atTop.2
        ⟨0, fun t ht => hx.nonneg hγ.le hτ hφ'.2 t (by linarith)⟩)
      rcases hL0.lt_or_eq with h | h
      · have hLc := (hx.isPositiveEquilibrium_of_tendsto hκ hτ hL h).eq hγ.le hκ hτ hc
        rw [← hLc] at hL
        exact hL
      · exact (hx.not_tendsto_zero hγ.le hμ.le hκ hτ (hR.1 hR1) hφ (h ▸ hL)).elim
  · have hφ' : NonnegativeHistory τ φ := ⟨hφ.1, fun s hs => (hφ.2 s hs).le⟩
    obtain ⟨L, hL⟩ := hx.exists_tendsto hγ.le hμ hκ hτ hφ'
    exact ⟨L, ge_of_tendsto hL (eventually_atTop.2
      ⟨0, fun t ht => hx.nonneg hγ.le hτ hφ'.2 t (by linarith)⟩), hL⟩
  · rw [reproductionNumber, reproductionNumber]
    have := Real.exp_lt_exp.2 (show -μ * τ₂ < -μ * τ₁ by nlinarith)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left this hγ) hμ
  · rw [reproductionNumber, div_le_one hμ, extinctionDelay, div_le_iff₀ hμ,
      Real.log_le_iff_le_exp (div_pos hγ hμ), div_le_iff₀ hμ,
      show -μ * τ = -(τ * μ) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _), mul_comm μ]

end WantedExt.Biology.CompetitionConsistentDelayedLogisticWanted
