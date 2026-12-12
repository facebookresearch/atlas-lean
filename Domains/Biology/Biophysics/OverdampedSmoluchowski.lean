/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Current identities and stationary drift in a periodic potential

The tilted potential `WantedExt.Biology.OverdampedSmoluchowskiWanted.tiltedPotential`, the
probability current `WantedExt.Biology.OverdampedSmoluchowskiWanted.probabilityCurrent`, the
reduced-density predicate `WantedExt.Biology.OverdampedSmoluchowskiWanted.IsReducedDensity`,
the classical-solution predicate
`WantedExt.Biology.OverdampedSmoluchowskiWanted.IsSmoluchowskiSolution` and the mean drift
velocity `WantedExt.Biology.OverdampedSmoluchowskiWanted.meanDriftVelocity` are defined here.
For a classical reduced solution with positive period, friction, Boltzmann constant and
temperature, diffusion coefficient `D = kB T / γ` and a `C²`, `L`-periodic potential, the main
result proves positivity of the diffusion coefficient, the inverse-temperature identity,
interval integrability of the current and drift integrands, the Gibbs-factor form of the
current, and, for stationary densities, the vanishing spatial derivative of the current, a
single constant current value and mean drift `L * j`.

## Main results

- `WantedExt.Biology.OverdampedSmoluchowskiWanted.current_eq`: current identities and
stationary drift in a periodic potential.

Sources: H. Risken, *The Fokker–Planck Equation*, 2nd ed. (1989), Ch. 11, §§11.1–11.2,
https://doi.org/10.1007/978-3-642-61544-3; P. Reimann, *Brownian motors: noisy transport far
from equilibrium*, Physics Reports 361 (2002), Sec. 2, Eqs. (2.14), (2.21)–(2.30) and
(2.34)–(2.35), https://doi.org/10.1016/S0370-1573(01)00081-3.
-/

@[expose] public section

namespace WantedExt.Biology.OverdampedSmoluchowskiWanted

open MeasureTheory

/-- The tilted potential `Ũ(x) = U(x) - F x`. -/
def tiltedPotential (U : ℝ → ℝ) (F x : ℝ) : ℝ :=
  U x - F * x

/-- The probability current `J = -(U' - F) P / γ - D ∂ₓP`. -/
noncomputable def probabilityCurrent (γ D F : ℝ) (U : ℝ → ℝ)
    (P : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -(deriv U x - F) / γ * P x t - D * deriv (fun y => P y t) x

/-- For every `t ≥ 0`, `P(·, t)` is nonnegative, `L`-periodic and interval integrable on
`[0, L]`, and `∫₀ᴸ P(x, t) dx = 1`. -/
def IsReducedDensity (L : ℝ) (P : ℝ → ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → (∀ x, 0 ≤ P x t) ∧ Function.Periodic (fun x => P x t) L ∧
    IntervalIntegrable (fun x => P x t) volume 0 L ∧ (∫ x in 0..L, P x t) = 1

/-- `P` is a reduced density (`IsReducedDensity L P`); for every `t > 0` the slice `P(·, t)` is
`C²`; and for every `x` and `t > 0`, `∂ₜP(x, t)` exists and equals `-∂ₓJ(x, t)`, where `J` is the
probability current for `γ, D, F, U`. The spatial derivatives use `deriv`, which is zero at a point
of nondifferentiability. -/
def IsSmoluchowskiSolution (L γ D F : ℝ) (U : ℝ → ℝ) (P : ℝ → ℝ → ℝ) : Prop :=
  IsReducedDensity L P ∧
    (∀ t, 0 < t → ContDiff ℝ 2 (fun x => P x t)) ∧
    ∀ x t, 0 < t → HasDerivAt (P x)
      (-deriv (fun y => probabilityCurrent γ D F U P y t) x) t

/-- The mean drift velocity `v(t) = ∫₀ᴸ (-(U'(x) - F)/γ) P(x, t) dx`: the drift coefficient
`-(U' - F)/γ` averaged against `P(·, t)` over one cell `[0, L]`. -/
noncomputable def meanDriftVelocity (L γ F : ℝ) (U : ℝ → ℝ)
    (P : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in 0..L, -(deriv U x - F) / γ * P x t

/-- **Current identities and stationary drift in a periodic potential.**
For positive period `L`, friction `γ`, Boltzmann constant `kB` and temperature `T`, set
`D = kB T / γ` and `β = (kB T)⁻¹`. For any constant real force `F` and `C²`, `L`-periodic potential
`U`, a classical reduced solution obeys, for every `t > 0`, `∂ₜP = -∂ₓJ`, where
`J = -(U' - F) P / γ - D ∂ₓP = -D exp(-β Ũ) ∂ₓ(exp(β Ũ) P)` and `Ũ = U - F x`. Moreover `D > 0` and
`β = (γ D)⁻¹`. The current and drift integrands are interval integrable. If the time derivative of
the density vanishes at every positive time, the spatial derivative of the current vanishes, the
current has a single constant value `j`, and the mean drift is `v = L j`. No zero-current condition
is imposed.

This records the classical formulation: `C²` spatial slices and existing time derivatives on
`(0, ∞)` supply the regularity implicit in the differential equation; normalization is also
required at time zero. Sources: H. Risken, *The Fokker–Planck Equation*, 2nd ed. (1989), Ch. 11,
§§11.1–11.2, https://doi.org/10.1007/978-3-642-61544-3; P. Reimann, *Brownian motors: noisy
transport far from equilibrium*, Physics Reports 361 (2002), Sec. 2, Eqs. (2.14), (2.21)–(2.30)
and (2.34)–(2.35), https://doi.org/10.1016/S0370-1573(01)00081-3. -/
public theorem current_eq (L γ kB T D F : ℝ) (hL : 0 < L) (hγ : 0 < γ)
    (hkB : 0 < kB) (hT : 0 < T) (hD : D = kB * T / γ)
    (U : ℝ → ℝ) (hU : ContDiff ℝ 2 U) (hperiod : Function.Periodic U L)
    (P : ℝ → ℝ → ℝ) (hP : IsSmoluchowskiSolution L γ D F U P) :
    let β : ℝ := (kB * T)⁻¹
    0 < D ∧ β = (γ * D)⁻¹ ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun x => probabilityCurrent γ D F U P x t) volume 0 L ∧
        IntervalIntegrable (fun x => -(deriv U x - F) / γ * P x t) volume 0 L) ∧
      (∀ x t, 0 < t →
        DifferentiableAt ℝ (fun y => Real.exp (β * tiltedPotential U F y) * P y t) x ∧
        probabilityCurrent γ D F U P x t =
          -D * Real.exp (-β * tiltedPotential U F x) *
            deriv (fun y => Real.exp (β * tiltedPotential U F y) * P y t) x) ∧
      ((∀ x t, 0 < t → deriv (P x) t = 0) →
        (∀ x t, 0 < t →
          HasDerivAt (fun y => probabilityCurrent γ D F U P y t) 0 x) ∧
        ∃ j : ℝ, (∀ x t, 0 < t → probabilityCurrent γ D F U P x t = j) ∧
          ∀ t, 0 < t → meanDriftVelocity L γ F U P t = L * j)
    := by
  obtain ⟨hρ, hC, hJ⟩ := hP
  have _ : 0 < L := hL
  have _ : Function.Periodic U L := hperiod
  have hkBT : 0 < kB * T := mul_pos hkB hT
  have hkBTne : kB * T ≠ 0 := ne_of_gt hkBT
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have hDpos : 0 < D := by
    rw [hD]
    exact div_pos hkBT hγ
  have hUdiff : Differentiable ℝ U := hU.differentiable (by decide)
  have hUderiv_diff : Differentiable ℝ (deriv U) := hU.differentiable_deriv_two
  have hUderiv_cont : Continuous (deriv U) := hU.continuous_deriv (by decide)
  intro β
  have hDβ : D * β = 1 / γ := by
    change D * (kB * T)⁻¹ = 1 / γ
    rw [hD, div_mul_eq_mul_div, mul_inv_cancel₀ hkBTne]
  refine ⟨hDpos, ?_, ?_, ?_, ?_⟩
  · change (kB * T)⁻¹ = (γ * D)⁻¹
    have hγD : γ * D = kB * T := by
      rw [hD, ← mul_div_assoc, mul_div_cancel_left₀ _ hγne]
    rw [hγD]
  · intro t ht
    have hCt : ContDiff ℝ 2 (fun x => P x t) := hC t ht
    have hPt_cont : Continuous (fun x => P x t) := hCt.continuous
    have hPt'_cont : Continuous (deriv fun x => P x t) :=
      hCt.continuous_deriv (by decide)
    have hdrift_cont : Continuous fun x => -(deriv U x - F) / γ * P x t :=
      ((hUderiv_cont.sub continuous_const).neg.div_const γ).mul hPt_cont
    refine ⟨?_, hdrift_cont.intervalIntegrable 0 L⟩
    have heq : (fun x => probabilityCurrent γ D F U P x t)
        = (fun x => -(deriv U x - F) / γ * P x t) - fun x => D * deriv (fun y => P y t) x :=
      rfl
    rw [heq]
    exact (hdrift_cont.sub (hPt'_cont.const_mul D)).intervalIntegrable 0 L
  · intro x t ht
    have hCt : ContDiff ℝ 2 (fun x => P x t) := hC t ht
    have hPt_diff : Differentiable ℝ (fun x => P x t) := hCt.differentiable (by decide)
    have hF : Differentiable ℝ (fun y => F * y) := differentiable_id.const_mul F
    have htilt : Differentiable ℝ (fun y => tiltedPotential U F y) := by
      have heq : (fun y => tiltedPotential U F y) = U - fun y => F * y := rfl
      rw [heq]
      exact hUdiff.sub hF
    have htilt_deriv : deriv (fun y => tiltedPotential U F y) x = deriv U x - F := by
      have heq : (fun y => tiltedPotential U F y) = U - fun y => F * y := rfl
      have hlin : deriv (fun y => F * y) x = F := by
        have h := (hasDerivAt_id x).const_mul F
        rw [mul_one] at h
        exact h.deriv
      rw [heq, deriv_sub (hUdiff x) (hF x), hlin]
    have hE : DifferentiableAt ℝ (fun y => Real.exp (β * tiltedPotential U F y)) x :=
      ((htilt x).const_mul β).exp
    have hprod : DifferentiableAt ℝ
        (fun y => Real.exp (β * tiltedPotential U F y) * P y t) x := by
      have heq : (fun y => Real.exp (β * tiltedPotential U F y) * P y t)
          = (fun y => Real.exp (β * tiltedPotential U F y)) * (fun y => P y t) := rfl
      rw [heq]
      exact hE.mul (hPt_diff x)
    refine ⟨hprod, ?_⟩
    have hexp_clean : deriv (fun y => Real.exp (β * tiltedPotential U F y)) x
        = Real.exp (β * tiltedPotential U F x) * deriv (fun y => β * tiltedPotential U F y) x :=
      deriv_exp ((htilt x).const_mul β)
    have hcm_clean : deriv (fun y => β * tiltedPotential U F y) x
        = β * deriv (fun y => tiltedPotential U F y) x :=
      deriv_const_mul β (htilt x)
    have hderiv_prod : deriv (fun y => Real.exp (β * tiltedPotential U F y) * P y t) x
        = Real.exp (β * tiltedPotential U F x) * (β * (deriv U x - F)) * P x t
          + Real.exp (β * tiltedPotential U F x) * deriv (fun y => P y t) x := by
      have heq : (fun y => Real.exp (β * tiltedPotential U F y) * P y t)
          = (fun y => Real.exp (β * tiltedPotential U F y)) * (fun y => P y t) := rfl
      rw [heq, deriv_mul hE (hPt_diff x), hexp_clean, hcm_clean, htilt_deriv]
    have hexp : Real.exp (-β * tiltedPotential U F x) * Real.exp (β * tiltedPotential U F x)
        = 1 := by
      rw [← Real.exp_add]
      have h0 : -β * tiltedPotential U F x + β * tiltedPotential U F x = 0 := by ring
      rw [h0, Real.exp_zero]
    have hJval : probabilityCurrent γ D F U P x t
        = -(deriv U x - F) / γ * P x t - D * deriv (fun y => P y t) x := rfl
    rw [hJval, hderiv_prod]
    linear_combination ((P x t * (deriv U x - F)) / γ + D * deriv (fun y => P y t) x) * hexp +
      ((P x t * (deriv U x - F)) *
        (Real.exp (-β * tiltedPotential U F x) * Real.exp (β * tiltedPotential U F x))) * hDβ
  · intro hstat
    have hsta : ∀ x t, 0 < t →
        HasDerivAt (fun y => probabilityCurrent γ D F U P y t) 0 x := by
      intro x t ht
      have hCt : ContDiff ℝ 2 (fun x => P x t) := hC t ht
      have hPt_diff : Differentiable ℝ (fun x => P x t) := hCt.differentiable (by decide)
      have hPt'_diff : Differentiable ℝ (deriv fun x => P x t) := hCt.differentiable_deriv_two
      have hJ_diff : DifferentiableAt ℝ (fun y => probabilityCurrent γ D F U P y t) x := by
        have heq : (fun y => probabilityCurrent γ D F U P y t)
            = (fun y => -(deriv U y - F) / γ * P y t) - fun y => D * deriv (fun z => P z t) y :=
          rfl
        rw [heq]
        refine DifferentiableAt.sub ?_ ((hPt'_diff x).const_mul D)
        have heq2 : (fun y => -(deriv U y - F) / γ * P y t)
            = (fun y => -(deriv U y - F) / γ) * (fun y => P y t) := rfl
        rw [heq2]
        refine DifferentiableAt.mul ?_ (hPt_diff x)
        have heq3 : (fun y => -(deriv U y - F) / γ)
            = fun y => (-(deriv U - fun _ : ℝ => F)) y / γ := rfl
        rw [heq3]
        exact ((hUderiv_diff x).sub (differentiableAt_const F)).neg.div_const γ
      have hJ0 : deriv (fun y => probabilityCurrent γ D F U P y t) x = 0 := by
        have hder := (hJ x t ht).deriv
        rw [hstat x t ht] at hder
        exact neg_eq_zero.mp hder.symm
      have h := hJ_diff.hasDerivAt
      rw [hJ0] at h
      exact h
    have htime_const : ∀ x t t', 0 < t → 0 < t' → P x t = P x t' := by
      intro x t t' ht ht'
      have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
      have hconn : IsPreconnected (Set.Ioi (0 : ℝ)) := (convex_Ioi 0).isPreconnected
      have hdiff : DifferentiableOn ℝ (P x) (Set.Ioi 0) := by
        intro s hs
        exact ((hJ x s hs).differentiableAt).differentiableWithinAt
      have heq : Set.EqOn (deriv (P x)) 0 (Set.Ioi 0) := by
        intro s hs
        exact hstat x s hs
      exact hopen.is_const_of_deriv_eq_zero hconn hdiff heq ht ht'
    have hspace_const : ∀ t, 0 < t → ∀ x x',
        probabilityCurrent γ D F U P x t = probabilityCurrent γ D F U P x' t := by
      intro t ht x x'
      refine is_const_of_deriv_eq_zero (𝕜 := ℝ)
        (f := fun y => probabilityCurrent γ D F U P y t) ?_ ?_ x x'
      · intro y
        exact (hsta y t ht).differentiableAt
      · intro y
        exact (hsta y t ht).deriv
    have hall : ∀ x t, 0 < t → probabilityCurrent γ D F U P x t
        = probabilityCurrent γ D F U P 0 1 := by
      intro x t ht
      have hPt : ∀ y, P y t = P y 1 := fun y => htime_const y t 1 ht one_pos
      have hfun : (fun y => P y t) = (fun y => P y 1) := funext hPt
      have hJtime : probabilityCurrent γ D F U P x t
          = probabilityCurrent γ D F U P x 1 := by
        unfold probabilityCurrent
        rw [hPt x, hfun]
      rw [hJtime]
      exact hspace_const 1 one_pos x 0
    refine ⟨hsta, probabilityCurrent γ D F U P 0 1, hall, ?_⟩
    · intro t ht
      have hJc : ∀ x, probabilityCurrent γ D F U P x t
          = probabilityCurrent γ D F U P 0 1 :=
        fun x => hall x t ht
      have hdecomp : (fun x => -(deriv U x - F) / γ * P x t)
          = fun x => probabilityCurrent γ D F U P 0 1 + D * deriv (fun y => P y t) x := by
        funext x
        rw [← hJc x]
        unfold probabilityCurrent
        ring
      have hCt : ContDiff ℝ 2 (fun x => P x t) := hC t ht
      have hderiv_int : IntervalIntegrable (deriv fun x => P x t) volume 0 L :=
        (hCt.continuous_deriv (by decide)).intervalIntegrable 0 L
      have hconst_int :
          IntervalIntegrable (fun _ : ℝ => probabilityCurrent γ D F U P 0 1) volume 0 L :=
        intervalIntegrable_const
      have hFTC : (∫ y in 0..L, deriv (fun x => P x t) y) = P L t - P 0 t :=
        intervalIntegral.integral_deriv_eq_sub (fun y _ => (hCt.differentiable (by decide)) y)
          hderiv_int
      obtain ⟨-, hPper, -, -⟩ := hρ t (le_of_lt ht)
      have hPL : P L t = P 0 t := by
        have h := hPper 0
        simpa using h
      calc meanDriftVelocity L γ F U P t
          = ∫ x in 0..L, (probabilityCurrent γ D F U P 0 1
            + D * deriv (fun y => P y t) x) := by
              unfold meanDriftVelocity
              rw [hdecomp]
        _ = (∫ x in 0..L, probabilityCurrent γ D F U P 0 1)
            + ∫ x in 0..L, D * deriv (fun y => P y t) x :=
            intervalIntegral.integral_add hconst_int (hderiv_int.const_mul D)
        _ = L * probabilityCurrent γ D F U P 0 1 := by
            have h1 : (∫ x in 0..L, probabilityCurrent γ D F U P 0 1)
                = L * probabilityCurrent γ D F U P 0 1 := by
              rw [intervalIntegral.integral_const]
              simp
            have h2 : (∫ x in 0..L, D * deriv (fun y => P y t) x) = 0 := by
              have e : (∫ x in 0..L, D * deriv (fun y => P y t) x)
                  = D * (P L t - P 0 t) := by
                rw [intervalIntegral.integral_const_mul, hFTC]
              rw [e, hPL, sub_self, mul_zero]
            rw [h1, h2, add_zero]

end WantedExt.Biology.OverdampedSmoluchowskiWanted
