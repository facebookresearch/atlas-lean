/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The Cahn–Hilliard–Darcy tumour model with mass sources

The tumour-growth model of Abatangelo, Cavaterra, Grasselli and Wu: in a bounded domain
`Ω ⊆ ℝ²` with smooth boundary, over a time interval `(0, T)`, the difference of volume fractions
`φ ∈ [-1, 1]` (`φ = 1` tumour, `φ = -1` healthy tissue), the chemical potential `μ`, the
volume-averaged velocity `u` and the pressure `P` solve the Cahn–Hilliard–Darcy system with mass
sources
`ν(φ) u = -∇P + μ ∇φ`, `div u = S`, `φₜ + div(φ u) = Δμ + S + R`, `μ = -Δφ + Ψ'(φ)`,
with `u · n = ∂ₙ μ = ∂ₙ φ = 0` on `∂Ω` and `φ(0) = φ₀`. Here `S` is a given mass exchange of zero
spatial mean and `R` is a distributed control (a drug or nutrient supply). The potential is the
singular potential `Ψ(s) = F(s) - Θ₀ s² / 2` (`potential`) with `F` satisfying the source's
(A1) and (A1)′ (`IsSingularPotential`), the Flory–Huggins potential (`floryHuggins`) being the
model case (`isSingularPotential_floryHuggins`), and the viscosity `ν` is unmatched
(`IsViscosity`).

This file sets up the domain (`SmoothDomain`), the potential and viscosity hypotheses, the mass
sources and initial data, the mean constraint, the strong solutions of the state system
(`Model.IsStrongSolution`) and the weak solutions of the backward adjoint system of the control
problem (`Model.IsAdjointState`). It proves that the Flory–Huggins potential satisfies (A1) and
(A1)′ and that the resulting `Ψ` is even with `Ψ''(0) < 0` and `Ψ''(s) → +∞` as `s → 1⁻`, and
that the source's literal reading of (A2) is
unsatisfiable (`not_literal_viscosity_bounds`). The control problem is in
`Domains.Biology.CancerGenomics.CahnHilliardDarcyControl`; the well-posedness, existence and
optimality theorems are in `WantedExt.Biology.CancerGenomics.CahnHilliardDarcyControlWanted`.

## Conventions

Points of `ℝ²` are `E 2`, time-dependent functions are maps `ℝ → E 2 → ℝ`, a vector field is
given by its two components, and function spaces are those of
`MathlibExt.Analysis.PDE.CylinderSobolev`. Derivatives of `F` and `ν` are classical (`deriv`,
`iteratedDeriv`); those of `F` are used on `(-1, 1)` only, where `F` is `C⁵`.

## References

* M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, "Optimal distributed control for a
  Cahn-Hilliard-Darcy system with mass sources, unmatched viscosities and singular potential",
  arXiv:2308.01569v3 (2024), <https://arxiv.org/abs/2308.01569>: system (1.3)–(1.4),
  assumptions (A1), (A1)′, (A2), (A3) and the constraint (3.3), Theorem 3.1, Proposition 3.2,
  the adjoint system (5.27)–(5.34) with its weak form (5.43), and Remarks 3.1 and 3.3. Published
  version: ESAIM Control Optim. Calc. Var. 30 (2024), 52, <https://doi.org/10.1051/cocv/2024041>.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CahnHilliardDarcy

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev

/-! ### The domain -/

/-- **Bounded planar domain with smooth boundary.** A set `Ω = {x ∈ ℝ² | ρ(x) < 0}` given by a
`C^∞` function `ρ : ℝ² → ℝ` whose derivative does not vanish at any point of `{ρ = 0}`, with `Ω`
bounded and connected. It models the domain "`Ω ⊂ ℝ²` a bounded domain with smooth boundary `∂Ω`"
of the source.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, "Optimal distributed control for a
Cahn-Hilliard-Darcy system with mass sources, unmatched viscosities and singular potential",
arXiv:2308.01569v3 (2024), Theorem 3.1. -/
structure SmoothDomain where
  /-- The defining function. -/
  ρ : E 2 → ℝ
  smooth : ContDiff ℝ ∞ ρ
  regular : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0
  bounded : Bornology.IsBounded {x | ρ x < 0}
  connected : IsConnected {x | ρ x < 0}

namespace SmoothDomain

/-- **The domain as a set.** `Ω = {x ∈ ℝ² | ρ(x) < 0}` for the defining function `ρ`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Theorem
3.1 (the domain `Ω`). -/
def carrier (D : SmoothDomain) : Set (E 2) :=
  {x | D.ρ x < 0}

theorem isOpen_carrier (D : SmoothDomain) : IsOpen D.carrier :=
  isOpen_lt D.smooth.continuous continuous_const

theorem volume_carrier_lt_top (D : SmoothDomain) : volume D.carrier < ⊤ :=
  D.bounded.measure_lt_top

theorem volume_carrier_pos (D : SmoothDomain) : 0 < volume D.carrier :=
  D.isOpen_carrier.measure_pos volume D.connected.nonempty

theorem volume_carrier_toReal_pos (D : SmoothDomain) : 0 < (volume D.carrier).toReal :=
  ENNReal.toReal_pos D.volume_carrier_pos.ne' D.volume_carrier_lt_top.ne

end SmoothDomain

/-! ### The potential and the viscosity -/

/-- **Singular potential.** `Ψ(s) = F(s) - Θ₀ s² / 2`, the free-energy density of the
model, with `F` its singular part.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (3.1). -/
noncomputable def potential (F : ℝ → ℝ) (Θ₀ s : ℝ) : ℝ :=
  F s - Θ₀ / 2 * s ^ 2

/-- **Assumptions (A1) and (A1)′ on the singular part of the potential.** For constants `Θ` and
`Θ₀`, the function `F : ℝ → ℝ` (used on `[-1, 1]`) satisfies:
* (A1) `F` is continuous on `[-1, 1]` and `C²` on `(-1, 1)`, `F'(s) → -∞` as `s → -1⁺` and
  `F'(s) → +∞` as `s → 1⁻`, `F'' ≥ Θ > 0` on `(-1, 1)`, `Θ₀ > Θ`, and for some `κ ∈ (0, 1)`, `F''`
  is non-decreasing on `[1 - κ, 1)` and non-increasing on `(-1, -1 + κ]`;
* (A1)′ `F` is `C⁵` on `(-1, 1)`, `F'''(s) s ≥ 0` and `F⁽⁴⁾(s) > 0` for
  `s ∈ (-1, -1 + κ] ∪ [1 - κ, 1)` (the same `κ`, as in the source's Remark 3.3), and
  `|F''(s)| ≤ C e^{C |F'(s)|}` on `(-1, 1)` for a constant `C > 0`.

Derivatives are classical (`deriv`, `iteratedDeriv`), on the open interval `(-1, 1)`. The source's
normalization `F(0) = F'(0) = 0` is "without loss of generality" and is not assumed.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
3, (A1) and (A1)′. -/
def IsSingularPotential (F : ℝ → ℝ) (Θ Θ₀ : ℝ) : Prop :=
  ContinuousOn F (Icc (-1) 1) ∧ ContDiffOn ℝ 5 F (Ioo (-1) 1) ∧
    Tendsto (deriv F) (𝓝[>] (-1)) atBot ∧ Tendsto (deriv F) (𝓝[<] 1) atTop ∧
    0 < Θ ∧ (∀ s ∈ Ioo (-1 : ℝ) 1, Θ ≤ iteratedDeriv 2 F s) ∧ Θ < Θ₀ ∧
    (∃ κ ∈ Ioo (0 : ℝ) 1,
      MonotoneOn (iteratedDeriv 2 F) (Ico (1 - κ) 1) ∧
      AntitoneOn (iteratedDeriv 2 F) (Ioc (-1) (-1 + κ)) ∧
      ∀ s ∈ Ioc (-1) (-1 + κ) ∪ Ico (1 - κ) 1,
        0 ≤ iteratedDeriv 3 F s * s ∧ 0 < iteratedDeriv 4 F s) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv 2 F s| ≤ C * Real.exp (C * |deriv F s|)

/-- **Flory–Huggins mixing entropy.** `F(s) = Θ/2 [(1 + s) ln(1 + s) + (1 - s) ln(1 - s)]`, read
at `s = ±1` with `0 · ln 0 = 0`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (3.2). -/
noncomputable def floryHuggins (Θ s : ℝ) : ℝ :=
  Θ / 2 * ((1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s))

/-- **Unmatched viscosity, assumption (A2) as used.** `ν` is `C³` on `ℝ` with
`0 < ν_* ≤ ν ≤ ν^*` and `|ν'|, |ν''|, |ν'''| ≤ ν^*` on `ℝ`. The source writes these bounds as
`0 < ν_* ≤ ν, ν', ν'', ν''' ≤ ν^*`; read literally, the lower bound on `ν'` is incompatible with
the bounds on `ν` (`not_literal_viscosity_bounds`), so the derivative bounds are taken in absolute
value.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (A2). -/
def IsViscosity (ν : ℝ → ℝ) (νlo νhi : ℝ) : Prop :=
  ContDiff ℝ 3 ν ∧ 0 < νlo ∧
    ∀ s, νlo ≤ ν s ∧ ν s ≤ νhi ∧ |deriv ν s| ≤ νhi ∧ |iteratedDeriv 2 ν s| ≤ νhi ∧
      |iteratedDeriv 3 ν s| ≤ νhi

/-! ### The Flory–Huggins potential -/

private theorem fh_pos_add {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : 0 < 1 + s := by
  linarith [hs.1]

private theorem fh_pos_sub {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - s := by
  linarith [hs.2]

private theorem fh_pos_sq {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - s ^ 2 := by
  nlinarith [fh_pos_add hs, fh_pos_sub hs]

private theorem hasDerivAt_floryHuggins (Θ : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (floryHuggins Θ) (Θ / 2 * (Real.log (1 + s) - Real.log (1 - s))) s := by
  have ha := fh_pos_add hs
  have hb := fh_pos_sub hs
  have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 s := (hasDerivAt_id' s).const_add 1
  have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) s := (hasDerivAt_id' s).const_sub 1
  have := ((h1.fun_mul (h1.log ha.ne')).fun_add (h2.fun_mul (h2.log hb.ne'))).const_mul (Θ / 2)
  unfold floryHuggins
  convert this using 1
  rw [mul_one_div_cancel ha.ne', show (1 - s) * (-1 / (1 - s)) = -1 by field_simp]
  ring

private theorem hasDerivAt_fh1 (Θ : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => Θ / 2 * (Real.log (1 + y) - Real.log (1 - y))) (Θ / (1 - s ^ 2)) s := by
  have ha := fh_pos_add hs
  have hb := fh_pos_sub hs
  have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 s := (hasDerivAt_id' s).const_add 1
  have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) s := (hasDerivAt_id' s).const_sub 1
  have := ((h1.log ha.ne').sub (h2.log hb.ne')).const_mul (Θ / 2)
  convert this using 1
  have : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
  rw [this]
  field_simp
  ring

private theorem hasDerivAt_fh2 (Θ : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => Θ / (1 - y ^ 2)) (2 * Θ * s / (1 - s ^ 2) ^ 2) s := by
  have hc := fh_pos_sq hs
  have h : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * s)) s := by
    simpa using ((hasDerivAt_pow 2 s).const_sub 1)
  have := (hasDerivAt_const s Θ).div h hc.ne'
  convert this using 1
  ring

private theorem hasDerivAt_fh3 (Θ : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => 2 * Θ * y / (1 - y ^ 2) ^ 2)
      (2 * Θ * (1 + 3 * s ^ 2) / (1 - s ^ 2) ^ 3) s := by
  have hc := fh_pos_sq hs
  have h : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * s)) s := by
    simpa using ((hasDerivAt_pow 2 s).const_sub 1)
  have hn : HasDerivAt (fun y : ℝ => 2 * Θ * y) (2 * Θ) s := by
    simpa using (hasDerivAt_id' s).const_mul (2 * Θ)
  have := hn.fun_div (h.fun_pow 2) (pow_pos hc 2).ne'
  convert this using 1
  field_simp
  ring

private theorem eqOn_deriv_floryHuggins (Θ : ℝ) :
    EqOn (deriv (floryHuggins Θ)) (fun y => Θ / 2 * (Real.log (1 + y) - Real.log (1 - y)))
      (Ioo (-1) 1) :=
  fun _ hs => (hasDerivAt_floryHuggins Θ hs).deriv

private theorem eqOn_iteratedDeriv_two_floryHuggins (Θ : ℝ) :
    EqOn (iteratedDeriv 2 (floryHuggins Θ)) (fun y => Θ / (1 - y ^ 2)) (Ioo (-1) 1) := by
  intro s hs
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
      (eqOn_deriv_floryHuggins Θ))]
  exact (hasDerivAt_fh1 Θ hs).deriv

private theorem eqOn_iteratedDeriv_three_floryHuggins (Θ : ℝ) :
    EqOn (iteratedDeriv 3 (floryHuggins Θ)) (fun y => 2 * Θ * y / (1 - y ^ 2) ^ 2)
      (Ioo (-1) 1) := by
  intro s hs
  rw [iteratedDeriv_succ,
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
      (eqOn_iteratedDeriv_two_floryHuggins Θ))]
  exact (hasDerivAt_fh2 Θ hs).deriv

private theorem eqOn_iteratedDeriv_four_floryHuggins (Θ : ℝ) :
    EqOn (iteratedDeriv 4 (floryHuggins Θ))
      (fun y => 2 * Θ * (1 + 3 * y ^ 2) / (1 - y ^ 2) ^ 3) (Ioo (-1) 1) := by
  intro s hs
  rw [iteratedDeriv_succ,
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
      (eqOn_iteratedDeriv_three_floryHuggins Θ))]
  exact (hasDerivAt_fh3 Θ hs).deriv

/-- **Derivatives of the Flory–Huggins entropy.** On `(-1, 1)`,
`F'(s) = Θ/2 (ln(1 + s) - ln(1 - s))`, `F''(s) = Θ / (1 - s²)`, `F'''(s) = 2Θ s / (1 - s²)²` and
`F⁽⁴⁾(s) = 2Θ (1 + 3s²) / (1 - s²)³` for `F = floryHuggins Θ`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (3.2). -/
theorem floryHuggins_derivs (Θ : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    deriv (floryHuggins Θ) s = Θ / 2 * (Real.log (1 + s) - Real.log (1 - s)) ∧
      iteratedDeriv 2 (floryHuggins Θ) s = Θ / (1 - s ^ 2) ∧
      iteratedDeriv 3 (floryHuggins Θ) s = 2 * Θ * s / (1 - s ^ 2) ^ 2 ∧
      iteratedDeriv 4 (floryHuggins Θ) s = 2 * Θ * (1 + 3 * s ^ 2) / (1 - s ^ 2) ^ 3 :=
  ⟨eqOn_deriv_floryHuggins Θ hs, eqOn_iteratedDeriv_two_floryHuggins Θ hs,
    eqOn_iteratedDeriv_three_floryHuggins Θ hs, eqOn_iteratedDeriv_four_floryHuggins Θ hs⟩

private theorem continuous_floryHuggins (Θ : ℝ) : Continuous (floryHuggins Θ) :=
  continuous_const.mul ((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)))

private theorem tendsto_one_sub_nhdsGT : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.2 hs

private theorem tendsto_one_add_nhdsGT :
    Tendsto (fun s : ℝ => 1 + s) (𝓝[>] (-1)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun s : ℝ => 1 + s) (𝓝 (-1)) (𝓝 (1 + -1)) := tendsto_const_nhds.add tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : -1 < s := hs
    exact (by linarith : (0 : ℝ) < 1 + s)

private theorem one_div_le_exp_abs {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    1 / (1 - s ^ 2) ≤ Real.exp |Real.log (1 + s) - Real.log (1 - s)| := by
  have ha := fh_pos_add hs
  have hb := fh_pos_sub hs
  have hab : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
  rw [hab]
  rcases le_total 0 s with h0 | h0
  · have hla : 0 ≤ Real.log (1 + s) := Real.log_nonneg (by linarith)
    calc 1 / ((1 + s) * (1 - s)) ≤ 1 / (1 - s) := by
          apply one_div_le_one_div_of_le hb
          nlinarith
      _ = Real.exp (-Real.log (1 - s)) := by rw [Real.exp_neg, Real.exp_log hb, one_div]
      _ ≤ Real.exp |Real.log (1 + s) - Real.log (1 - s)| := by
          apply Real.exp_le_exp.2
          calc -Real.log (1 - s) ≤ Real.log (1 + s) - Real.log (1 - s) := by linarith
            _ ≤ _ := le_abs_self _
  · have hlb : 0 ≤ Real.log (1 - s) := Real.log_nonneg (by linarith)
    calc 1 / ((1 + s) * (1 - s)) ≤ 1 / (1 + s) := by
          apply one_div_le_one_div_of_le ha
          nlinarith
      _ = Real.exp (-Real.log (1 + s)) := by rw [Real.exp_neg, Real.exp_log ha, one_div]
      _ ≤ Real.exp |Real.log (1 + s) - Real.log (1 - s)| := by
          apply Real.exp_le_exp.2
          calc -Real.log (1 + s) ≤ -(Real.log (1 + s) - Real.log (1 - s)) := by linarith
            _ ≤ _ := neg_le_abs _

/-- **The Flory–Huggins potential satisfies (A1) and (A1)′.** For `0 < Θ < Θ₀`, the mixing entropy
`F(s) = Θ/2 [(1 + s) ln(1 + s) + (1 - s) ln(1 - s)]` satisfies the assumptions (A1) and (A1)′ of
Abatangelo, Cavaterra, Grasselli and Wu: the physically relevant case of the source's Remark 3.1.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Remarks
3.1 and 3.3. -/
theorem isSingularPotential_floryHuggins {Θ Θ₀ : ℝ} (hΘ : 0 < Θ) (hΘ₀ : Θ < Θ₀) :
    IsSingularPotential (floryHuggins Θ) Θ Θ₀ := by
  have hd := eqOn_deriv_floryHuggins Θ
  have h2 := eqOn_iteratedDeriv_two_floryHuggins Θ
  refine ⟨(continuous_floryHuggins Θ).continuousOn, ?_, ?_, ?_, hΘ, ?_, hΘ₀,
    ⟨1 / 2, ?_, ?_, ?_, ?_⟩, Θ + 2 / Θ, by positivity, ?_⟩
  · intro s hs
    have ha := fh_pos_add hs
    have hb := fh_pos_sub hs
    refine ContDiffAt.contDiffWithinAt ?_
    unfold floryHuggins
    exact contDiffAt_const.mul (((contDiffAt_const.add contDiffAt_id).mul
      ((contDiffAt_const.add contDiffAt_id).log ha.ne')).add
      ((contDiffAt_const.sub contDiffAt_id).mul ((contDiffAt_const.sub contDiffAt_id).log hb.ne')))
  · have hlim : Tendsto (fun y : ℝ => Θ / 2 * (Real.log (1 + y) + -Real.log (1 - y)))
        (𝓝[>] (-1)) atBot := by
      refine Tendsto.const_mul_atBot (by positivity) (Tendsto.atBot_add
        (Real.tendsto_log_nhdsGT_zero.comp tendsto_one_add_nhdsGT) (C := -Real.log 2) ?_)
      have : Tendsto (fun y : ℝ => -Real.log (1 - y)) (𝓝 (-1)) (𝓝 (-Real.log (1 - -1))) :=
        ((Real.continuousAt_log (by norm_num)).tendsto.comp
          (tendsto_const_nhds.sub tendsto_id)).neg
      have h2' : (1 : ℝ) - -1 = 2 := by norm_num
      rw [h2'] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < 1 by norm_num)] with y hy
    rw [hd hy]
    ring
  · have hlim : Tendsto (fun y : ℝ => Θ / 2 * (Real.log (1 + y) + -Real.log (1 - y)))
        (𝓝[<] 1) atTop := by
      refine Tendsto.const_mul_atTop (by positivity) (Tendsto.add_atTop (C := Real.log 2) ?_
        (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_one_sub_nhdsGT)))
      have : Tendsto (fun y : ℝ => Real.log (1 + y)) (𝓝 1) (𝓝 (Real.log (1 + 1))) :=
        (Real.continuousAt_log (by norm_num)).tendsto.comp (tendsto_const_nhds.add tendsto_id)
      have h2' : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h2'] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with y hy
    rw [hd hy]
    ring
  · intro s hs
    rw [h2 hs]
    have hc := fh_pos_sq hs
    rw [le_div_iff₀ hc]
    nlinarith [sq_nonneg s]
  · norm_num
  · intro a ha b hb hab
    have ha' : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
    have hb' : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hb.1], hb.2⟩
    rw [h2 ha', h2 hb']
    apply div_le_div_of_nonneg_left hΘ.le (fh_pos_sq hb')
    nlinarith [ha.1]
  · intro a ha b hb hab
    have ha' : a ∈ Ioo (-1 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
    have hb' : b ∈ Ioo (-1 : ℝ) 1 := ⟨hb.1, by linarith [hb.2]⟩
    rw [h2 ha', h2 hb']
    apply div_le_div_of_nonneg_left hΘ.le (fh_pos_sq ha')
    nlinarith [hb.2]
  · intro s hs
    have hs' : s ∈ Ioo (-1 : ℝ) 1 := by
      rcases hs with hs | hs
      · exact ⟨hs.1, by linarith [hs.2]⟩
      · exact ⟨by linarith [hs.1], hs.2⟩
    have hc := fh_pos_sq hs'
    rw [eqOn_iteratedDeriv_three_floryHuggins Θ hs', eqOn_iteratedDeriv_four_floryHuggins Θ hs']
    refine ⟨?_, by positivity⟩
    have : 2 * Θ * s / (1 - s ^ 2) ^ 2 * s = 2 * Θ * s ^ 2 / (1 - s ^ 2) ^ 2 := by ring
    rw [this]
    positivity
  · intro s hs
    rw [h2 hs, hd hs]
    have hc := fh_pos_sq hs
    set L := Real.log (1 + s) - Real.log (1 - s)
    have hexp := one_div_le_exp_abs hs
    have hC1 : Θ ≤ Θ + 2 / Θ := by
      have : 0 < 2 / Θ := by positivity
      linarith
    have hC2 : |L| ≤ (Θ + 2 / Θ) * |Θ / 2 * L| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Θ / 2)]
      have : (Θ + 2 / Θ) * (Θ / 2) = Θ ^ 2 / 2 + 1 := by field_simp
      nlinarith [abs_nonneg L, sq_nonneg Θ]
    rw [abs_of_pos (by positivity : (0 : ℝ) < Θ / (1 - s ^ 2))]
    calc Θ / (1 - s ^ 2) = Θ * (1 / (1 - s ^ 2)) := by ring
      _ ≤ Θ * Real.exp |L| := by gcongr
      _ ≤ (Θ + 2 / Θ) * Real.exp ((Θ + 2 / Θ) * |Θ / 2 * L|) := by gcongr

/-- **Symmetry and curvature of the Flory–Huggins potential.** Let `F = floryHuggins Θ`,
`Ψ(s) = F(s) - Θ₀ s²/2`, `Ψ' = F' - Θ₀ s` and `Ψ'' = F'' - Θ₀`. For `0 < Θ < Θ₀`:
`Ψ(-s) = Ψ(s)` for every `s`, `Ψ'(0) = 0`, `Ψ''(0) < 0`, and `Ψ''(s) → +∞` as `s → 1⁻`. The value
`Ψ''(0) = Θ - Θ₀` follows from `floryHuggins_derivs`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (1.2)
and Remark 3.1. -/
theorem potential_floryHuggins_symmetric_curvature {Θ Θ₀ : ℝ} (hΘ : 0 < Θ) (hΘ₀ : Θ < Θ₀) :
    (∀ s, potential (floryHuggins Θ) Θ₀ (-s) = potential (floryHuggins Θ) Θ₀ s) ∧
      deriv (floryHuggins Θ) 0 - Θ₀ * 0 = 0 ∧
      iteratedDeriv 2 (floryHuggins Θ) 0 - Θ₀ < 0 ∧
      Tendsto (fun s => iteratedDeriv 2 (floryHuggins Θ) s - Θ₀) (𝓝[<] 1) atTop := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  refine ⟨fun s => ?_, ?_, ?_, ?_⟩
  · simp only [potential, floryHuggins, sub_neg_eq_add, neg_sq]
    ring_nf
  · rw [eqOn_deriv_floryHuggins Θ h0]
    simp
  · rw [eqOn_iteratedDeriv_two_floryHuggins Θ h0]
    simpa using hΘ₀
  · have hsq : Tendsto (fun s : ℝ => 1 - s ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => 1 - s ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) :=
          tendsto_const_nhds.sub (tendsto_id.pow 2)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with s hs
        exact fh_pos_sq hs
    have hlim := tendsto_atTop_add_const_right _ (-Θ₀)
      ((tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop hΘ)
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with s hs
    rw [eqOn_iteratedDeriv_two_floryHuggins Θ hs]
    simp [div_eq_mul_inv, sub_eq_add_neg]

/-- **A bounded viscosity cannot have derivative bounded below by a positive constant.** No
differentiable `ν : ℝ → ℝ` satisfies `ν_* ≤ ν(s) ≤ ν^*` and `ν'(s) ≥ ν_*` for all `s ∈ ℝ` with
`ν_* > 0`: integrating `ν' ≥ ν_*` gives `ν(s) ≥ ν(0) + ν_* s`, which exceeds `ν^*` for large `s`.
So the bounds `0 < ν_* ≤ ν, ν', ν'', ν''' ≤ ν^*` written in the source's (A2) are read as
`IsViscosity`, with the derivative bounds in absolute value.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (A2). -/
theorem not_literal_viscosity_bounds {ν : ℝ → ℝ} {νlo νhi : ℝ} (hν : Differentiable ℝ ν)
    (hlo : 0 < νlo) : ¬ ∀ s, νlo ≤ ν s ∧ ν s ≤ νhi ∧ νlo ≤ deriv ν s := by
  intro h
  have hhi : 0 < νhi := hlo.trans_le ((h 0).1.trans (h 0).2.1)
  have key := mul_sub_le_image_sub_of_le_deriv hν (fun x => (h x).2.2) (x := 0)
    (y := νhi / νlo + 1) (by positivity)
  have h1 := (h (νhi / νlo + 1)).2.1
  have h2 := (h 0).1
  have : νlo * (νhi / νlo + 1 - 0) = νhi + νlo := by field_simp; ring
  linarith

/-! ### The model -/

/-- **Cahn–Hilliard–Darcy tumour model.** The structural data: the domain `Ω`, the final time `T`,
the singular part `F` of the potential and the parameter `Θ₀` of `Ψ(s) = F(s) - Θ₀ s²/2`, and the
viscosity `ν`. The hypotheses (`0 < T`, `IsSingularPotential`, `IsViscosity`) are stated on the
results that use them.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), system
(1.3)–(1.4) and assumptions (A1), (A1)′, (A2) of Section 3. -/
structure Model where
  /-- The spatial domain `Ω ⊆ ℝ²`. -/
  Ω : SmoothDomain
  /-- The final time. -/
  T : ℝ
  /-- The singular part of the potential. -/
  F : ℝ → ℝ
  /-- The quadratic coefficient `Θ₀` of the potential. -/
  Θ₀ : ℝ
  /-- The viscosity. -/
  ν : ℝ → ℝ

/-- **State of the model.** The two components of the velocity `u`, the pressure `P`, the phase
field `φ` and the chemical potential `μ`, as functions of time and space.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), system
(1.4) and Theorem 3.1. -/
structure State where
  /-- The components `u₀, u₁` of the volume-averaged velocity. -/
  u : Fin 2 → ℝ → E 2 → ℝ
  /-- The pressure. -/
  P : ℝ → E 2 → ℝ
  /-- The phase field: the difference of the tumour and healthy volume fractions. -/
  φ : ℝ → E 2 → ℝ
  /-- The chemical potential. -/
  μ : ℝ → E 2 → ℝ

/-- **Adjoint state.** The adjoint velocity `w`, the adjoint pressure `π`, the costate `ρ` and the
auxiliary variable `ζ` of the backward adjoint system.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), the
adjoint system (5.27)–(5.34). -/
structure Adjoint where
  /-- The components of the adjoint velocity. -/
  w : Fin 2 → ℝ → E 2 → ℝ
  /-- The adjoint pressure. -/
  π : ℝ → E 2 → ℝ
  /-- The costate. -/
  ρ : ℝ → E 2 → ℝ
  /-- The auxiliary variable `ζ = Δρ + w · ∇φ`. -/
  ζ : ℝ → E 2 → ℝ

namespace Model

variable (M : Model)

/-- **Space-time domain `Q` of the model.** `Q = Ω × (0, T)`, written time first as the
cylinder `(0, T) × Ω` (`cylinder`).

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
2 (`Q = Ω × (0, T)`). -/
def Q : Set (ℝ × E 2) :=
  cylinder M.T M.Ω.carrier

/-- **Mass source, assumption (A3).** `S ∈ L²(0, T; V₀) ∩ H¹(0, T; L²(Ω))`, where
`V₀ = {v ∈ H¹(Ω) | v̄ = 0}`: `S ∈ L²(0, T; H¹(Ω))`, `S(t)` has zero spatial mean for almost every
`t`, and `S ∈ H¹(0, T; L²(Ω))`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (A3). -/
def IsSource (S : ℝ → E 2 → ℝ) : Prop :=
  MemLqSobolev 2 1 2 M.T M.Ω.carrier S ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 M.T), ∫ x in M.Ω.carrier, S t x = 0) ∧
    MemH1TimeSobolev 0 M.T M.Ω.carrier S

/-- **Norm of the mass source.** `‖S‖_{L²(0,T;H¹(Ω)) ∩ H¹(0,T;L²(Ω))}`, the sum of the norms of
`S` in `L²(0, T; H¹(Ω))` and `L²(0, T; L²(Ω))` and of `∂ₜS` in `L²(0, T; L²(Ω))`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024),
Proposition 3.2. -/
noncomputable def sourceNorm (S : ℝ → E 2 → ℝ) : ℝ≥0∞ :=
  lqSobolevNorm 2 1 2 M.T M.Ω.carrier S + lqSobolevNorm 2 0 2 M.T M.Ω.carrier S +
    timeDerivNorm 0 M.T M.Ω.carrier S

/-- **Admissible initial datum.** `φ₀ ∈ H²_N(Ω) = {v ∈ H²(Ω) | ∂ₙ v = 0 on ∂Ω}` with mean
`φ̄₀ ∈ (-1, 1)`, `|φ₀| < 1` almost everywhere, and
`μ̃₀ = -Δφ₀ + F'(φ₀) ∈ H¹(Ω)`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Theorem
3.1 and (S3). -/
def IsInitialDatum (φ₀ : E 2 → ℝ) : Prop :=
  MemSobolevOn 2 2 M.Ω.carrier φ₀ ∧ HasZeroNormalDerivOn M.Ω.carrier φ₀ ∧
    |spatialMean M.Ω.carrier φ₀| < 1 ∧ (∀ᵐ x ∂volume.restrict M.Ω.carrier, |φ₀ x| < 1) ∧
    ∃ L : E 2 → ℝ, IsWeakLaplacianOn M.Ω.carrier φ₀ L ∧
      MemSobolevOn 1 2 M.Ω.carrier fun x => -L x + deriv M.F (φ₀ x)

/-- **Bound on the initial datum.** `‖φ₀‖_{H²(Ω)} ≤ K` and `‖-Δφ₀ + F'(φ₀)‖_{H¹(Ω)} ≤ K`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024),
Proposition 3.2. -/
def InitialBound (φ₀ : E 2 → ℝ) (K : ℝ) : Prop :=
  sobolevNorm 2 2 M.Ω.carrier φ₀ ≤ ENNReal.ofReal K ∧
    ∃ L : E 2 → ℝ, IsWeakLaplacianOn M.Ω.carrier φ₀ L ∧
      sobolevNorm 1 2 M.Ω.carrier (fun x => -L x + deriv M.F (φ₀ x)) ≤ ENNReal.ofReal K

/-- **Mean constraint (3.3).** `|φ̄₀ + ∫₀ᵗ R̄(τ) dτ| ≤ 1 - δ` for every `t ∈ [0, T]`, where `v̄` is
the spatial mean over `Ω` (`spatialMean`).

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (3.3). -/
def MeanConstraint (φ₀ : E 2 → ℝ) (R : ℝ → E 2 → ℝ) (δ : ℝ) : Prop :=
  ∀ t ∈ Icc 0 M.T,
    |spatialMean M.Ω.carrier φ₀ + ∫ τ in 0..t, spatialMean M.Ω.carrier (R τ)| ≤ 1 - δ

/-- **Strong solution of the state system.** `s = (u, P, φ, μ)` is a strong solution on `[0, T]` of
the Cahn–Hilliard–Darcy system with mass source `S`, control `R` and initial datum `φ₀`:
* regularity: `u ∈ L^∞(0, T; H¹(Ω))`, `P ∈ L^∞(0, T; H²(Ω) ∩ L²₀(Ω))`,
  `φ ∈ C([0, T]; H³(Ω)) ∩ L²(0, T; H⁵(Ω)) ∩ H¹(0, T; H¹(Ω))`,
  `μ ∈ C([0, T]; H¹(Ω)) ∩ L²(0, T; H³(Ω))` with `‖∂ₜμ‖_{L²(0,T;(H¹(Ω))')} < ∞` in the sense of
  `dualTimeDerivNorm`, `Ψ''(φ) = F''(φ) - Θ₀ ∈ L^∞(0, T; L^p(Ω))` for every `p ∈ [2, ∞)`, and
  `|φ| < 1` almost everywhere in `Q`;
* there are `∇P`, `∇φ`, `∇μ`, `∇u`, `Δφ`, `Δμ` and `∂ₜφ` in `L²(Q)` such that, for almost every
  `t`, `∇P(t)`, `∇φ(t)`, `∇μ(t)`, `∇u(t)` are weak partial derivatives and `Δφ(t)`, `Δμ(t)` weak
  Laplacians on `Ω` of `P(t)`, `φ(t)`, `μ(t)`, `u(t)`, `∂ₜφ` is a weak time derivative of `φ` on
  `Q`, and almost everywhere in `Q`:
  `ν(φ) u = -∇P + μ ∇φ`, `div u = S`, `∂ₜφ + div(φ u) = Δμ + S + R` and `μ = -Δφ + Ψ'(φ)`, with
  `Ψ'(s) = F'(s) - Θ₀ s`, `div u = ∂₀u₀ + ∂₁u₁` and `div(φ u)` expanded as `u · ∇φ + φ div u`;
* `u · n = ∂ₙ μ = ∂ₙ φ = 0` on `∂Ω` for almost every `t` (`HasZeroNormalComponentOn`,
  `HasZeroNormalDerivOn`), and `φ(0) = φ₀` almost everywhere in `Ω`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Theorem
3.1. -/
def IsStrongSolution (S R : ℝ → E 2 → ℝ) (φ₀ : E 2 → ℝ) (s : State) : Prop :=
  (∀ i, MemLqSobolev ⊤ 1 2 M.T M.Ω.carrier (s.u i)) ∧
  MemLqSobolev ⊤ 2 2 M.T M.Ω.carrier s.P ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 M.T), ∫ x in M.Ω.carrier, s.P t x = 0) ∧
  MemCSobolev 3 M.T M.Ω.carrier s.φ ∧ MemLqSobolev 2 5 2 M.T M.Ω.carrier s.φ ∧
  MemH1TimeSobolev 1 M.T M.Ω.carrier s.φ ∧
  MemCSobolev 1 M.T M.Ω.carrier s.μ ∧ MemLqSobolev 2 3 2 M.T M.Ω.carrier s.μ ∧
  dualTimeDerivNorm M.T M.Ω.carrier s.μ < ⊤ ∧
  (∀ p : ℝ≥0∞, 2 ≤ p → p < ⊤ →
    MemLqSobolev ⊤ 0 p M.T M.Ω.carrier fun t x => iteratedDeriv 2 M.F (s.φ t x) - M.Θ₀) ∧
  (∀ᵐ q ∂volume.restrict M.Q, |s.φ q.1 q.2| < 1) ∧
  ∃ (dP dφ dμ : Fin 2 → ℝ → E 2 → ℝ) (du : Fin 2 → Fin 2 → ℝ → E 2 → ℝ)
    (Δφ Δμ φt : ℝ → E 2 → ℝ),
    (∀ i, MemLp (Function.uncurry (dP i)) 2 (volume.restrict M.Q) ∧
      MemLp (Function.uncurry (dφ i)) 2 (volume.restrict M.Q) ∧
      MemLp (Function.uncurry (dμ i)) 2 (volume.restrict M.Q) ∧
      ∀ j, MemLp (Function.uncurry (du i j)) 2 (volume.restrict M.Q)) ∧
    MemLp (Function.uncurry Δφ) 2 (volume.restrict M.Q) ∧
    MemLp (Function.uncurry Δμ) 2 (volume.restrict M.Q) ∧
    MemLp (Function.uncurry φt) 2 (volume.restrict M.Q) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 M.T),
      (∀ i, IsWeakDerivOn M.Ω.carrier (Pi.single i 1) (s.P t) (dP i t) ∧
        IsWeakDerivOn M.Ω.carrier (Pi.single i 1) (s.φ t) (dφ i t) ∧
        IsWeakDerivOn M.Ω.carrier (Pi.single i 1) (s.μ t) (dμ i t) ∧
        ∀ j, IsWeakDerivOn M.Ω.carrier (Pi.single j 1) (s.u i t) (du i j t)) ∧
      IsWeakLaplacianOn M.Ω.carrier (s.φ t) (Δφ t) ∧
      IsWeakLaplacianOn M.Ω.carrier (s.μ t) (Δμ t)) ∧
    IsWeakTimeDerivOn M.T M.Ω.carrier s.φ φt ∧
    (∀ᵐ q ∂volume.restrict M.Q,
      (∀ i, M.ν (s.φ q.1 q.2) * s.u i q.1 q.2 =
        -dP i q.1 q.2 + s.μ q.1 q.2 * dφ i q.1 q.2) ∧
      du 0 0 q.1 q.2 + du 1 1 q.1 q.2 = S q.1 q.2 ∧
      φt q.1 q.2 + ∑ i, (s.u i q.1 q.2 * dφ i q.1 q.2 + s.φ q.1 q.2 * du i i q.1 q.2) =
        Δμ q.1 q.2 + S q.1 q.2 + R q.1 q.2 ∧
      s.μ q.1 q.2 = -Δφ q.1 q.2 + (deriv M.F (s.φ q.1 q.2) - M.Θ₀ * s.φ q.1 q.2)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 M.T),
      HasZeroNormalComponentOn M.Ω.carrier (fun i => s.u i t) ∧
      HasZeroNormalDerivOn M.Ω.carrier (s.μ t) ∧ HasZeroNormalDerivOn M.Ω.carrier (s.φ t)) ∧
    ∀ᵐ x ∂volume.restrict M.Ω.carrier, s.φ 0 x = φ₀ x

/-- **Equality of states.** Two states agree as strong solutions: `u`, `P` and `μ` agree almost
everywhere in `Q`, and `φ(t)` agrees almost everywhere in `Ω` for every `t ∈ [0, T]`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Theorem
3.1. -/
def StateEq (s s' : State) : Prop :=
  (∀ i, Function.uncurry (s.u i) =ᵐ[volume.restrict M.Q] Function.uncurry (s'.u i)) ∧
    Function.uncurry s.P =ᵐ[volume.restrict M.Q] Function.uncurry s'.P ∧
    Function.uncurry s.μ =ᵐ[volume.restrict M.Q] Function.uncurry s'.μ ∧
    ∀ t ∈ Icc 0 M.T, s.φ t =ᵐ[volume.restrict M.Ω.carrier] s'.φ t

/-- **Weak solution of the backward adjoint system.** For weights `α₁, α₂`, targets `φ_Ω`, `φ_Q`
and a state `s = (u*, P*, φ*, μ*)`, `a = (w, π, ρ, ζ)` is a weak solution of the adjoint system
(5.27)–(5.34) with the regularity (5.35)–(5.36) of the source's Lemma 5.2:
* `ρ ∈ C([0, T]; H¹(Ω)) ∩ L²(0, T; H³(Ω))` with `‖∂ₜρ‖_{L²(0,T;(H¹(Ω))')} < ∞` in the sense of
  `dualTimeDerivNorm`, `ζ ∈ L²(0, T; H¹(Ω))`, `w ∈ L²(0, T; H¹(Ω))`,
  `π ∈ L²(0, T; H²(Ω) ∩ L²₀(Ω))`;
* there are `∇π`, `∇ρ`, `∇ζ`, `∇φ*`, `∇μ*`, `∇w`, `Δρ`, `Δπ` and `Δφ*` in `L²(Q)` that are, for
  almost every `t`, weak partial derivatives and weak Laplacians on `Ω` of the corresponding
  functions at time `t`, such that almost everywhere in `Q`: `ν(φ*) w = ∇π - ρ ∇φ*`, `div w = 0`,
  `Δπ = div(ρ ∇φ*) + ν'(φ*) ∇φ* · w` with `div(ρ ∇φ*) = ∇ρ · ∇φ* + ρ Δφ*`, and
  `ζ = Δρ + w · ∇φ*`;
* `∂ₙ ρ = w · n = ∂ₙ π = 0` on `∂Ω` for almost every `t`, and `ρ(T) = α₁ (φ*(T) - φ_Ω)` almost
  everywhere in `Ω`;
* the backward equation
  `-∂ₜρ - u* · ∇ρ + Δζ - Ψ''(φ*) ζ + w · ∇μ* + ν'(φ*) u* · w = α₂ (φ* - φ_Q)` with `∂ₙ ζ = 0`
  holds in the weak form (5.43), integrated in time against smooth functions `ψ` compactly
  supported in `(0, T) × ℝ²` (`IsTimeTestFunction`):
  `∬_Q (ρ ∂ₜψ - (u* · ∇ρ) ψ - ∇ζ · ∇ψ - Ψ''(φ*) ζ ψ + (w · ∇μ*) ψ + ν'(φ*) (u* · w) ψ)
    = ∬_Q α₂ (φ* - φ_Q) ψ`,
  where `Ψ''(s) = F''(s) - Θ₀`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), the
adjoint system (5.27)–(5.34), Lemma 5.2 with (5.35), (5.36) and the weak form (5.43), and
Proposition 5.2. -/
def IsAdjointState (α₁ α₂ : ℝ) (φΩ : E 2 → ℝ) (φQ : ℝ → E 2 → ℝ) (s : State) (a : Adjoint) :
    Prop :=
  MemCSobolev 1 M.T M.Ω.carrier a.ρ ∧ MemLqSobolev 2 3 2 M.T M.Ω.carrier a.ρ ∧
  dualTimeDerivNorm M.T M.Ω.carrier a.ρ < ⊤ ∧ MemLqSobolev 2 1 2 M.T M.Ω.carrier a.ζ ∧
  (∀ i, MemLqSobolev 2 1 2 M.T M.Ω.carrier (a.w i)) ∧ MemLqSobolev 2 2 2 M.T M.Ω.carrier a.π ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 M.T), ∫ x in M.Ω.carrier, a.π t x = 0) ∧
  ∃ (dπ dρ dζ dφ dμ : Fin 2 → ℝ → E 2 → ℝ) (dw : Fin 2 → Fin 2 → ℝ → E 2 → ℝ)
    (Δρ Δπ Δφ : ℝ → E 2 → ℝ),
    (∀ i, MemLp (Function.uncurry (dπ i)) 2 (volume.restrict M.Q) ∧
      MemLp (Function.uncurry (dρ i)) 2 (volume.restrict M.Q) ∧
      MemLp (Function.uncurry (dζ i)) 2 (volume.restrict M.Q) ∧
      MemLp (Function.uncurry (dφ i)) 2 (volume.restrict M.Q) ∧
      MemLp (Function.uncurry (dμ i)) 2 (volume.restrict M.Q) ∧
      ∀ j, MemLp (Function.uncurry (dw i j)) 2 (volume.restrict M.Q)) ∧
    MemLp (Function.uncurry Δρ) 2 (volume.restrict M.Q) ∧
    MemLp (Function.uncurry Δπ) 2 (volume.restrict M.Q) ∧
    MemLp (Function.uncurry Δφ) 2 (volume.restrict M.Q) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 M.T),
      (∀ i, IsWeakDerivOn M.Ω.carrier (Pi.single i 1) (a.π t) (dπ i t) ∧
        IsWeakDerivOn M.Ω.carrier (Pi.single i 1) (a.ρ t) (dρ i t) ∧
        IsWeakDerivOn M.Ω.carrier (Pi.single i 1) (a.ζ t) (dζ i t) ∧
        IsWeakDerivOn M.Ω.carrier (Pi.single i 1) (s.φ t) (dφ i t) ∧
        IsWeakDerivOn M.Ω.carrier (Pi.single i 1) (s.μ t) (dμ i t) ∧
        ∀ j, IsWeakDerivOn M.Ω.carrier (Pi.single j 1) (a.w i t) (dw i j t)) ∧
      IsWeakLaplacianOn M.Ω.carrier (a.ρ t) (Δρ t) ∧
      IsWeakLaplacianOn M.Ω.carrier (a.π t) (Δπ t) ∧
      IsWeakLaplacianOn M.Ω.carrier (s.φ t) (Δφ t)) ∧
    (∀ᵐ q ∂volume.restrict M.Q,
      (∀ i, M.ν (s.φ q.1 q.2) * a.w i q.1 q.2 =
        dπ i q.1 q.2 - a.ρ q.1 q.2 * dφ i q.1 q.2) ∧
      dw 0 0 q.1 q.2 + dw 1 1 q.1 q.2 = 0 ∧
      Δπ q.1 q.2 = (∑ i, dρ i q.1 q.2 * dφ i q.1 q.2) + a.ρ q.1 q.2 * Δφ q.1 q.2 +
        deriv M.ν (s.φ q.1 q.2) * ∑ i, dφ i q.1 q.2 * a.w i q.1 q.2 ∧
      a.ζ q.1 q.2 = Δρ q.1 q.2 + ∑ i, a.w i q.1 q.2 * dφ i q.1 q.2) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 M.T),
      HasZeroNormalDerivOn M.Ω.carrier (a.ρ t) ∧
      HasZeroNormalComponentOn M.Ω.carrier (fun i => a.w i t) ∧
      HasZeroNormalDerivOn M.Ω.carrier (a.π t)) ∧
    (∀ᵐ x ∂volume.restrict M.Ω.carrier, a.ρ M.T x = α₁ * (s.φ M.T x - φΩ x)) ∧
    ∀ ψ : ℝ → E 2 → ℝ, IsTimeTestFunction M.T ψ →
      ∫ q in M.Q, (a.ρ q.1 q.2 * timeDeriv ψ q.1 q.2 -
          (∑ i, s.u i q.1 q.2 * dρ i q.1 q.2) * ψ q.1 q.2 -
          ∑ i, dζ i q.1 q.2 * partialDeriv i (ψ q.1) q.2 -
          (iteratedDeriv 2 M.F (s.φ q.1 q.2) - M.Θ₀) * a.ζ q.1 q.2 * ψ q.1 q.2 +
          (∑ i, a.w i q.1 q.2 * dμ i q.1 q.2) * ψ q.1 q.2 +
          deriv M.ν (s.φ q.1 q.2) * (∑ i, s.u i q.1 q.2 * a.w i q.1 q.2) * ψ q.1 q.2) =
        ∫ q in M.Q, α₂ * (s.φ q.1 q.2 - φQ q.1 q.2) * ψ q.1 q.2

/-- **Difference norm of two states on `(0, t)` (left side of (3.8)).**
`‖φ₁ - φ₂‖_{H¹(0,t;L²(Ω)) ∩ C([0,t];H²(Ω)) ∩ L²(0,t;H⁴(Ω))} + ‖μ₁ - μ₂‖_{L²(0,t;H²(Ω))}
  + ‖u₁ - u₂‖_{L²(0,t;L⁴(Ω))} + ‖P₁ - P₂‖_{L²(0,t;W^{2,4/3}(Ω))}`, where each intersection norm is
the sum of its parts and the `L⁴` norm of `u` is the sum over its two components.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (3.8). -/
noncomputable def stateDiffNorm (t : ℝ) (s₁ s₂ : State) : ℝ≥0∞ :=
  lqSobolevNorm 2 0 2 t M.Ω.carrier (s₁.φ - s₂.φ) + timeDerivNorm 0 t M.Ω.carrier (s₁.φ - s₂.φ) +
    cSobolevNorm 2 t M.Ω.carrier (s₁.φ - s₂.φ) + lqSobolevNorm 2 4 2 t M.Ω.carrier (s₁.φ - s₂.φ) +
    lqSobolevNorm 2 2 2 t M.Ω.carrier (s₁.μ - s₂.μ) +
    ∑ i, lqSobolevNorm 2 0 4 t M.Ω.carrier (s₁.u i - s₂.u i) +
    lqSobolevNorm 2 2 (4 / 3) t M.Ω.carrier (s₁.P - s₂.P)

end Model

end Domains.Biology.CancerGenomics.CahnHilliardDarcy
