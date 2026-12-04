/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Domains.Biology.Epidemiology.SEIR
import MathlibExt.Analysis.ODE.IntegralEquationComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The constrained SEIR model: admissible set and robustly invariant box

The proportions `S`, `E`, `I` of susceptible, exposed and infectious individuals evolve under two
inputs, the contact rate `β(t)` and the removal rate `γ(t)`:

  `S' = -β S I`,   `E' = β S I - η E`,   `I' = η E - γ I`,

with incubation rate `η > 0`, `β(t) ∈ [β_min, β_nom]` and `γ(t) ∈ [γ_nom, γ_max]`, where
`0 < β_min < β_nom` and `0 < γ_nom < γ_max` (`Params.Valid`); the removed proportion `R` does not
enter the other equations and is not tracked. Inputs are Lebesgue measurable (`IsAdmissible`), so
trajectories are Carathéodory solutions (`IsSolution`). The state set `𝕏` (`stateSet`) consists
of the points of `[0, 1]³` with `S + E + I ≤ 1` and `I ≤ I_max`, the hospital-capacity constraint.

The admissible set `𝒜` (`admissibleSet`) contains the states of `𝕏` from which some admissible
input and some trajectory stay in `𝕏` for all `t ≥ 0`. The box `𝕏_M` (`box`) is the part of `𝕏`
with `S ≤ γ_nom / β_nom` and `E ≤ γ_nom I_max / η`. The disease-free states are `ℰ`
(`diseaseFree`, `E = I = 0`) and `ℰ_nom` (`diseaseFreeNom`, also `S ≤ γ_nom / β_nom`), and `𝒜'`
(`trimmedAdmissibleSet`) removes from `𝒜` its states with `S ≥ γ_nom / β_nom` and `I ≤ ε`. The
stage cost of model predictive control is `ℓ(x, u) = λ (E² + I²) + (1 - λ) ‖u - u_nom‖²`
(`stageCost`).

## Main results

All results except `isAdmissible_nominal` and `isLeast_stageCost` assume `Params.Valid`, an
admissible input and a trajectory; the hypotheses on the initial state are listed with each.

* `isAdmissible_nominal`: under `Params.Valid`, the nominal input `(β_nom, γ_nom)` is admissible.
* `IsSolution.nonneg`, `IsSolution.antitoneOn_S`, `IsSolution.mem_simplex`: from nonnegative
  initial proportions, `S`, `E`, `I` stay nonnegative and `S` is nonincreasing; if also
  `S + E + I ≤ 1` initially, every proportion stays in `[0, 1]` with `S + E + I ≤ 1`.
* `IsSolution.mem_box`, `box_subset_admissibleSet`: the box `𝕏_M` is robustly invariant (every
  admissible input keeps every trajectory from `𝕏_M` inside `𝕏_M`, so `I ≤ I_max` throughout), and
  `𝕏_M ⊆ 𝒜`.
* `IsSolution.integral_le`, `IsSolution.tendsto`: from nonnegative initial proportions with
  `S + E + I ≤ 1`, `∫₀ᵗ (E + I) ≤ 1 / η + 1 / γ_nom`, and every trajectory has a limit
  `S(t) → S_∞` with `E(t), I(t) → 0`; `IsSolution.limit_le_of_pos`: if moreover
  `E(0) + I(0) > 0`, then `S_∞ ≤ γ_max / β_min`.
* `exists_tendsto_of_mem_admissibleSet`: from every state of `𝒜` with `E + I > 0`, some admissible
  input keeps a trajectory in `𝕏` forever with `E, I → 0` and `lim S ≤ γ_max / β_min`.
* `IsSolution.exists_exp_decay_of_mem_box`, `IsSolution.limit_le_of_mem_box`: from `𝕏_M`, under
  every admissible input, `E + I ≤ C e^{-κ t}` with constants `C` and `κ > 0` depending on the
  trajectory, and `lim S ≤ γ_nom / β_nom`.
* `IsSolution.exposed_infected_ge`: from nonnegative initial proportions,
  `E(t) ≥ E(0) e^{-η t}` and `I(t) ≥ I(0) e^{-γ_max t}`.
* `isLeast_stageCost`: under `Params.Valid` and for `λ ≤ 1`, the least stage cost over the input
  box is `ℓ*(x) = λ (E² + I²)`; `IsSolution.integral_stageCost_nominal_le`: for `λ ≥ 0`, along a
  trajectory of the nominal input from nonnegative initial proportions with `S + E + I ≤ 1`,
  `∫₀ᵀ ℓ ≤ λ (1 / η + 1 / γ_nom)` for every `T ≥ 0`.

The model predictive control theorem of the source (a relaxed Lyapunov inequality for the
finite-horizon value function on `𝒜'`, recursive feasibility and convergence to `ℰ_nom`) is not
stated here.

## References

* W. Esterhuizen, P. Sauerteig, S. Streif and K. Worthmann, *MPC without Terminal Ingredients
  Tailored to the SEIR Compartmental Epidemic Model*, arXiv:2403.09151v2 (2024); Systems & Control
  Letters 193 (2024) 105908. Section 2.1 (the model, (2), `𝕏`, `𝕌`, `𝒰_∞`), Section 2.2 ((3),
  (4), (5), `ℰ`, `ℰ_nom`, Lemma 1), Section 3.1 ((6) and `ℓ*`), Section 3.3 (Lemma 2 and the
  proof of Theorem 1) and Appendix A.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Domains.Biology.Epidemiology.ConstrainedSEIRControl

/-- **Parameters of the constrained SEIR model.** The incubation rate `eta` (`η`), the input
bounds `betaMin ≤ β(t) ≤ betaNom` for the contact rate and `gammaNom ≤ γ(t) ≤ gammaMax` for the
removal rate, and the hospital capacity `iMax` (`I_max`) for the infectious proportion.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.1. -/
structure Params where
  /-- The incubation rate `η`; `1 / η` is the mean incubation time. -/
  eta : ℝ
  /-- The smallest allowed contact rate `β_min` (strongest social distancing). -/
  betaMin : ℝ
  /-- The nominal contact rate `β_nom` (no social distancing). -/
  betaNom : ℝ
  /-- The nominal removal rate `γ_nom` (no quarantine). -/
  gammaNom : ℝ
  /-- The largest allowed removal rate `γ_max` (strongest quarantine). -/
  gammaMax : ℝ
  /-- The hospital capacity `I_max` for the infectious proportion. -/
  iMax : ℝ

/-- **Standing hypotheses on the parameters.** `0 < η`, `0 < β_min < β_nom`,
`0 < γ_nom < γ_max` and `0 < I_max ≤ 1`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.1. -/
structure Params.Valid (p : Params) : Prop where
  /-- The incubation rate is positive. -/
  eta_pos : 0 < p.eta
  /-- The smallest contact rate is positive. -/
  betaMin_pos : 0 < p.betaMin
  /-- The smallest contact rate is less than the nominal one. -/
  betaMin_lt : p.betaMin < p.betaNom
  /-- The nominal removal rate is positive. -/
  gammaNom_pos : 0 < p.gammaNom
  /-- The nominal removal rate is less than the largest one. -/
  gammaNom_lt : p.gammaNom < p.gammaMax
  /-- The hospital capacity is positive. -/
  iMax_pos : 0 < p.iMax
  /-- The hospital capacity is at most the whole population. -/
  iMax_le_one : p.iMax ≤ 1

/-- **Admissible input.** A pair of Lebesgue-measurable functions `β, γ : ℝ → ℝ` with
`β(t) ∈ [β_min, β_nom]` and `γ(t) ∈ [γ_nom, γ_max]` at every time `t`: a representative, with
values in the input box `𝕌 = [β_min, β_nom] × [γ_nom, γ_max]` everywhere, of an element of
`𝒰_∞ = 𝓛([0, ∞), 𝕌)`. Only the values on `[0, ∞)` enter the dynamics.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.1
(the sets `𝕌` and `𝒰_∞`). -/
structure IsAdmissible (p : Params) (β γ : ℝ → ℝ) : Prop where
  /-- The contact rate is Lebesgue measurable. -/
  measurable_beta : Measurable β
  /-- The removal rate is Lebesgue measurable. -/
  measurable_gamma : Measurable γ
  /-- The contact rate lies in `[β_min, β_nom]`. -/
  beta_mem : ∀ t, β t ∈ Icc p.betaMin p.betaNom
  /-- The removal rate lies in `[γ_nom, γ_max]`. -/
  gamma_mem : ∀ t, γ t ∈ Icc p.gammaNom p.gammaMax

/-- **Trajectory of the controlled SEIR model.** `(S, E, I)` solves `S' = -β S I`,
`E' = β S I - η E`, `I' = η E - γ I` on `[0, ∞)` in the Carathéodory sense: `S`, `E` and `I`
are continuous on `[0, ∞)` and, for every `t ≥ 0`,
`S(t) = S(0) - ∫₀ᵗ β S I`, `E(t) = E(0) + ∫₀ᵗ (β S I - η E)` and
`I(t) = I(0) + ∫₀ᵗ (η E - γ I)`. No initial condition is imposed.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.1,
(2) and the locally absolutely continuous solutions described after it. -/
structure IsSolution (p : Params) (β γ S E I : ℝ → ℝ) : Prop where
  /-- The susceptible proportion is continuous on `[0, ∞)`. -/
  continuousOn_S : ContinuousOn S (Ici 0)
  /-- The exposed proportion is continuous on `[0, ∞)`. -/
  continuousOn_E : ContinuousOn E (Ici 0)
  /-- The infectious proportion is continuous on `[0, ∞)`. -/
  continuousOn_I : ContinuousOn I (Ici 0)
  /-- Integrated susceptible equation. -/
  S_eq : ∀ t, 0 ≤ t → S t = S 0 + ∫ s in (0 : ℝ)..t, -(β s * S s * I s)
  /-- Integrated exposed equation. -/
  E_eq : ∀ t, 0 ≤ t → E t = E 0 + ∫ s in (0 : ℝ)..t, (β s * S s * I s - p.eta * E s)
  /-- Integrated infectious equation. -/
  I_eq : ∀ t, 0 ≤ t → I t = I 0 + ∫ s in (0 : ℝ)..t, (p.eta * E s - γ s * I s)

/-- **State set.** `𝕏` is the set of states `x = (S, E, I)` with `S, E, I ∈ [0, 1]`,
`S + E + I ≤ 1` and the hospital-capacity constraint `I ≤ I_max`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.1
(the function `g` and the set `𝕏`). -/
def stateSet (p : Params) : Set (ℝ × ℝ × ℝ) :=
  {x | x.1 ∈ Icc 0 1 ∧ x.2.1 ∈ Icc 0 1 ∧ x.2.2 ∈ Icc 0 1 ∧ x.2.2 ≤ p.iMax ∧
    x.1 + x.2.1 + x.2.2 ≤ 1}

/-- **Admissible set (viability kernel).** `𝒜` is the set of states `x ∈ 𝕏` for which there are
an admissible input `(β, γ)` and a trajectory `(S, E, I)` with `(S(0), E(0), I(0)) = x` and
`(S(t), E(t), I(t)) ∈ 𝕏` for every `t ≥ 0`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.2,
(4). -/
def admissibleSet (p : Params) : Set (ℝ × ℝ × ℝ) :=
  {x | x ∈ stateSet p ∧ ∃ β γ S E I : ℝ → ℝ, IsAdmissible p β γ ∧ IsSolution p β γ S E I ∧
    (S 0, E 0, I 0) = x ∧ ∀ t, 0 ≤ t → (S t, E t, I t) ∈ stateSet p}

/-- **Invariant box.** `𝕏_M` is the set of states `x = (S, E, I) ∈ 𝕏` with
`S ≤ γ_nom / β_nom` and `E ≤ γ_nom I_max / η`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.2,
(3). -/
def box (p : Params) : Set (ℝ × ℝ × ℝ) :=
  {x | x ∈ stateSet p ∧ x.1 ≤ p.gammaNom / p.betaNom ∧ x.2.1 ≤ p.gammaNom * p.iMax / p.eta}

/-- **Disease-free equilibria.** `ℰ` is the set of states `x = (S, E, I) ∈ 𝕏` with
`E = I = 0`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.2
(the set `ℰ` after Lemma 1). -/
def diseaseFree (p : Params) : Set (ℝ × ℝ × ℝ) :=
  {x | x ∈ stateSet p ∧ x.2.1 = 0 ∧ x.2.2 = 0}

/-- **Disease-free equilibria in the box.** `ℰ_nom` is the set of states `x = (S, E, I) ∈ ℰ`
with `S ≤ γ_nom / β_nom`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.2
(the set `ℰ_nom` after Lemma 1). -/
def diseaseFreeNom (p : Params) : Set (ℝ × ℝ × ℝ) :=
  {x | x ∈ diseaseFree p ∧ x.1 ≤ p.gammaNom / p.betaNom}

/-- **Trimmed admissible set.** For `ε` (the source takes `0 < ε ≤ 1`), `𝒜' = 𝒜 \ 𝒩_ε`, where
`𝒩_ε` is the set of states `x = (S, E, I) ∈ 𝒜` with `S ≥ γ_nom / β_nom` and `I ≤ ε`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.2,
(5). -/
def trimmedAdmissibleSet (p : Params) (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  admissibleSet p \ {x | x ∈ admissibleSet p ∧ p.gammaNom / p.betaNom ≤ x.1 ∧ x.2.2 ≤ ε}

/-- **Quadratic stage cost.** For a weight `λ` (the source takes `λ ∈ (0, 1]`), a state
`x = (S, E, I)` and an input value `u = (β, γ)`,
`ℓ(x, u) = λ (E² + I²) + (1 - λ) ((β - β_nom)² + (γ - γ_nom)²)`, that is,
`λ ‖x‖²_Q + (1 - λ) ‖u - u_nom‖²` with `Q = diag(0, 1, 1)` and `u_nom = (β_nom, γ_nom)`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 3.1,
(6). -/
def stageCost (p : Params) (lam : ℝ) (x : ℝ × ℝ × ℝ) (u : ℝ × ℝ) : ℝ :=
  lam * (x.2.1 ^ 2 + x.2.2 ^ 2) + (1 - lam) * ((u.1 - p.betaNom) ^ 2 + (u.2 - p.gammaNom) ^ 2)

/-! ### Inputs and integrability -/

section Basic

variable {p : Params} {β γ S E I : ℝ → ℝ}

/-- **The nominal input is admissible.** Under `Params.Valid`, the constant input
`(β, γ) ≡ (β_nom, γ_nom)` is admissible.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.1
(the nominal values of the inputs). -/
theorem isAdmissible_nominal (hp : p.Valid) :
    IsAdmissible p (fun _ => p.betaNom) (fun _ => p.gammaNom) :=
  ⟨measurable_const, measurable_const, fun _ => ⟨hp.betaMin_lt.le, le_rfl⟩,
    fun _ => ⟨le_rfl, hp.gammaNom_lt.le⟩⟩

private theorem beta_nonneg (hp : p.Valid) (hu : IsAdmissible p β γ) (t : ℝ) : 0 ≤ β t :=
  hp.betaMin_pos.le.trans (hu.beta_mem t).1

private theorem gamma_nonneg (hp : p.Valid) (hu : IsAdmissible p β γ) (t : ℝ) : 0 ≤ γ t :=
  hp.gammaNom_pos.le.trans (hu.gamma_mem t).1

private theorem integrableOn_beta (hp : p.Valid) (hu : IsAdmissible p β γ) (T : ℝ) :
    IntegrableOn β (Icc 0 T) :=
  Measure.integrableOn_of_bounded (M := p.betaNom) measure_Icc_lt_top.ne
    hu.measurable_beta.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (beta_nonneg hp hu t)]
      exact (hu.beta_mem t).2)

private theorem integrableOn_gamma (hp : p.Valid) (hu : IsAdmissible p β γ) (T : ℝ) :
    IntegrableOn γ (Icc 0 T) :=
  Measure.integrableOn_of_bounded (M := p.gammaMax) measure_Icc_lt_top.ne
    hu.measurable_gamma.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gamma_nonneg hp hu t)]
      exact (hu.gamma_mem t).2)

private theorem integrableOn_mul {a g : ℝ → ℝ} {T : ℝ} (ha : IntegrableOn a (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) : IntegrableOn (fun s => a s * g s) (Icc 0 T) :=
  ha.mul_continuousOn hg isCompact_Icc

namespace IsSolution

variable (h : IsSolution p β γ S E I)
include h

private theorem cS (T : ℝ) : ContinuousOn S (Icc 0 T) := h.continuousOn_S.mono Icc_subset_Ici_self
private theorem cE (T : ℝ) : ContinuousOn E (Icc 0 T) := h.continuousOn_E.mono Icc_subset_Ici_self
private theorem cI (T : ℝ) : ContinuousOn I (Icc 0 T) := h.continuousOn_I.mono Icc_subset_Ici_self

private theorem int_inf (hp : p.Valid) (hu : IsAdmissible p β γ) (T : ℝ) :
    IntegrableOn (fun s => β s * S s * I s) (Icc 0 T) := by
  simpa only [mul_assoc] using
    integrableOn_mul (integrableOn_beta hp hu T) ((h.cS T).fun_mul (h.cI T))

private theorem int_rem (hp : p.Valid) (hu : IsAdmissible p β γ) (T : ℝ) :
    IntegrableOn (fun s => γ s * I s) (Icc 0 T) :=
  integrableOn_mul (integrableOn_gamma hp hu T) (h.cI T)

private theorem int_E (T : ℝ) : IntegrableOn (fun s => p.eta * E s) (Icc 0 T) :=
  ((h.cE T).const_smul p.eta).integrableOn_Icc

private theorem int_fS (hp : p.Valid) (hu : IsAdmissible p β γ) (T : ℝ) :
    IntegrableOn (fun s => -(β s * S s * I s)) (Icc 0 T) := (h.int_inf hp hu T).neg

private theorem int_fE (hp : p.Valid) (hu : IsAdmissible p β γ) (T : ℝ) :
    IntegrableOn (fun s => β s * S s * I s - p.eta * E s) (Icc 0 T) :=
  (h.int_inf hp hu T).sub (h.int_E T)

private theorem int_fI (hp : p.Valid) (hu : IsAdmissible p β γ) (T : ℝ) :
    IntegrableOn (fun s => p.eta * E s - γ s * I s) (Icc 0 T) :=
  (h.int_E T).sub (h.int_rem hp hu T)

end IsSolution

/-- If `F(t) = F(0) + ∫₀ᵗ f` on `[0, ∞)` with `f` integrable on every `[0, T]`, then
`F(t) - F(s) = ∫ₛᵗ f` for `0 ≤ s ≤ t`. -/
private theorem sub_eq_integral {F f : ℝ → ℝ}
    (heq : ∀ t, 0 ≤ t → F t = F 0 + ∫ r in (0 : ℝ)..t, f r)
    (hf : ∀ T, IntegrableOn f (Icc 0 T)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    F t - F s = ∫ r in s..t, f r := by
  have ht : 0 ≤ t := hs.trans hst
  have h1 : IntervalIntegrable f volume 0 t :=
    ((hf t).mono_set (uIcc_subset_Icc ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩)).intervalIntegrable
  have h2 : IntervalIntegrable f volume 0 s :=
    ((hf t).mono_set (uIcc_subset_Icc ⟨le_rfl, ht⟩ ⟨hs, hst⟩)).intervalIntegrable
  rw [heq t ht, heq s hs, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left h1 h2]

end Basic

/-! ### Nonnegativity, the simplex and the invariant box -/

section Invariance

variable {p : Params} {β γ S E I : ℝ → ℝ}

private theorem mul_lower {b s i B M : ℝ} (hb0 : 0 ≤ b) (hbB : b ≤ B) (hs : |s| ≤ M)
    (hi : |i| ≤ M) : -(B * M * (max (-s) 0 + max (-i) 0)) ≤ b * s * i := by
  have hM : 0 ≤ M := (abs_nonneg s).trans hs
  have hB : 0 ≤ B := hb0.trans hbB
  have hsum : 0 ≤ B * M * (max (-s) 0 + max (-i) 0) :=
    mul_nonneg (mul_nonneg hB hM) (add_nonneg (le_max_right _ _) (le_max_right _ _))
  rcases le_or_gt 0 s with hs0 | hs0 <;> rcases le_or_gt 0 i with hi0 | hi0
  · have : 0 ≤ b * s * i := mul_nonneg (mul_nonneg hb0 hs0) hi0
    linarith
  · rw [abs_of_nonneg hs0] at hs
    rw [max_eq_right (by linarith : -s ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ -i)]
    have h1 : b * s ≤ B * M := mul_le_mul hbB hs hs0 hB
    nlinarith
  · rw [abs_of_neg hs0] at hs
    rw [abs_of_nonneg hi0] at hi
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ -s), max_eq_right (by linarith : -i ≤ 0)]
    have h1 : b * i ≤ B * M := mul_le_mul hbB hi hi0 hB
    nlinarith
  · have : 0 ≤ s * i := mul_nonneg_of_nonpos_of_nonpos hs0.le hi0.le
    have : 0 ≤ b * s * i := by rw [mul_assoc]; exact mul_nonneg hb0 this
    linarith

/-- **Nonnegativity of trajectories.** Under `Params.Valid`, if `(β, γ)` is admissible, `(S, E, I)`
is a trajectory and `S(0), E(0), I(0) ≥ 0`, then `S(t), E(t), I(t) ≥ 0` for every `t ≥ 0`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.1
(the compartments are nonnegative proportions). -/
theorem IsSolution.nonneg (hp : p.Valid) (hu : IsAdmissible p β γ) (h : IsSolution p β γ S E I)
    (hS0 : 0 ≤ S 0) (hE0 : 0 ≤ E 0) (hI0 : 0 ≤ I 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S t ∧ 0 ≤ E t ∧ 0 ≤ I t := by
  obtain ⟨MS, hMS⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.cS t)
  obtain ⟨MI, hMI⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.cI t)
  set M := max (max MS MI) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hSM : ∀ r ∈ Icc 0 t, |S r| ≤ M := fun r hr =>
    (hMS r hr).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hIM : ∀ r ∈ Icc 0 t, |I r| ≤ M := fun r hr =>
    (hMI r hr).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hbn : 0 < p.betaNom := hp.betaMin_pos.trans hp.betaMin_lt
  have hK : 0 ≤ p.betaNom * M + p.eta := add_nonneg (mul_nonneg hbn.le hM0) hp.eta_pos.le
  have key : ∀ i : Fin 3, 0 ≤ (![S, E, I] : Fin 3 → ℝ → ℝ) i t := by
    intro i
    refine MathlibExt.Analysis.ODE.nonneg_of_integral_eq (y := ![S, E, I])
      (f := ![fun s => -(β s * S s * I s), fun s => β s * S s * I s - p.eta * E s,
        fun s => p.eta * E s - γ s * I s]) hK ?_ ?_ ?_ ?_ ?_ i ⟨ht, le_rfl⟩
    · intro j; fin_cases j
      exacts [h.cS t, h.cE t, h.cI t]
    · intro j; fin_cases j
      exacts [hS0, hE0, hI0]
    · intro j; fin_cases j
      exacts [h.int_fS hp hu t, h.int_fE hp hu t, h.int_fI hp hu t]
    · intro j s hs; fin_cases j
      exacts [h.S_eq s hs.1, h.E_eq s hs.1, h.I_eq s hs.1]
    · intro j r hr hneg
      have ha := le_max_right (-S r) 0
      have hb := le_max_right (-E r) 0
      have hc := le_max_right (-I r) 0
      have hBM := mul_nonneg hbn.le hM0
      have hsum : (∑ k : Fin 3, max (-(![S, E, I] : Fin 3 → ℝ → ℝ) k r) 0) =
          max (-S r) 0 + max (-E r) 0 + max (-I r) 0 := by
        simp [Fin.sum_univ_three]
      rw [hsum]
      fin_cases j
      · change S r < 0 at hneg
        change _ ≤ -(β r * S r * I r)
        have h1 := mul_lower (b := β r) (s := -S r) (i := I r) (beta_nonneg hp hu r)
          (hu.beta_mem r).2 (by rw [abs_neg]; exact hSM r hr) (hIM r hr)
        rw [neg_neg, max_eq_right hneg.le] at h1
        nlinarith [mul_nonneg hBM ha, mul_nonneg hBM hb, mul_nonneg hp.eta_pos.le ha,
          mul_nonneg hp.eta_pos.le hb, mul_nonneg hp.eta_pos.le hc]
      · change E r < 0 at hneg
        change _ ≤ β r * S r * I r - p.eta * E r
        have h1 := mul_lower (b := β r) (s := S r) (i := I r) (beta_nonneg hp hu r)
          (hu.beta_mem r).2 (hSM r hr) (hIM r hr)
        have h2 : 0 ≤ -(p.eta * E r) := by nlinarith [hp.eta_pos]
        nlinarith [mul_nonneg hBM hb, mul_nonneg hp.eta_pos.le ha,
          mul_nonneg hp.eta_pos.le hb, mul_nonneg hp.eta_pos.le hc]
      · change I r < 0 at hneg
        change _ ≤ p.eta * E r - γ r * I r
        have h1 : 0 ≤ -(γ r * I r) := by nlinarith [gamma_nonneg hp hu r]
        have h2 : -(p.eta * max (-E r) 0) ≤ p.eta * E r := by
          nlinarith [le_max_left (-E r) 0, hp.eta_pos]
        nlinarith [mul_nonneg hBM ha, mul_nonneg hBM hb, mul_nonneg hBM hc,
          mul_nonneg hp.eta_pos.le ha, mul_nonneg hp.eta_pos.le hc]
  exact ⟨key 0, key 1, key 2⟩

/-- **The susceptible proportion is nonincreasing.** Under `Params.Valid`, for an admissible
input and a trajectory with `S(0), E(0), I(0) ≥ 0`, `S` is antitone on `[0, ∞)`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.1,
(2) (the first component `-u₁ x₁ x₃` of `f`). -/
theorem IsSolution.antitoneOn_S (hp : p.Valid) (hu : IsAdmissible p β γ)
    (h : IsSolution p β γ S E I) (hS0 : 0 ≤ S 0) (hE0 : 0 ≤ E 0) (hI0 : 0 ≤ I 0) :
    AntitoneOn S (Ici 0) := by
  intro s hs t ht hst
  have hsub := sub_eq_integral h.S_eq (h.int_fS hp hu) hs hst
  have : ∫ r in s..t, -(β r * S r * I r) ≤ 0 := by
    have hi : IntervalIntegrable (fun r => -(β r * S r * I r)) volume s t :=
      ((h.int_fS hp hu t).mono_set (uIcc_subset_Icc ⟨hs, hst⟩ ⟨ht, le_rfl⟩)).intervalIntegrable
    have := intervalIntegral.integral_mono_on hst hi intervalIntegrable_const fun r hr => by
      obtain ⟨h1, -, h3⟩ := h.nonneg hp hu hS0 hE0 hI0 ((show (0 : ℝ) ≤ s from hs).trans hr.1)
      have := mul_nonneg (mul_nonneg (beta_nonneg hp hu r) h1) h3
      change -(β r * S r * I r) ≤ 0
      linarith
    simpa using this
  linarith

/-- The total `S + E + I` loses `∫₀ᵗ γ I`. -/
private theorem IsSolution.total_eq (hp : p.Valid) (hu : IsAdmissible p β γ)
    (h : IsSolution p β γ S E I) {t : ℝ} (ht : 0 ≤ t) :
    S t + E t + I t = S 0 + E 0 + I 0 - ∫ r in (0 : ℝ)..t, γ r * I r := by
  have hi : ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 t) → IntervalIntegrable g volume 0 t :=
    fun g hg => (hg.mono_set (uIcc_subset_Icc ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩)).intervalIntegrable
  have h1 := intervalIntegral.integral_add (hi _ (h.int_fS hp hu t)) (hi _ (h.int_fE hp hu t))
  have h2 := intervalIntegral.integral_add ((hi _ (h.int_fS hp hu t)).add
    (hi _ (h.int_fE hp hu t))) (hi _ (h.int_fI hp hu t))
  have h3 : ∫ r in (0 : ℝ)..t, ((-(β r * S r * I r) + (β r * S r * I r - p.eta * E r)) +
      (p.eta * E r - γ r * I r)) = ∫ r in (0 : ℝ)..t, -(γ r * I r) := by
    congr 1; funext r; ring
  have h4 : ∫ r in (0 : ℝ)..t, -(γ r * I r) = -∫ r in (0 : ℝ)..t, γ r * I r :=
    intervalIntegral.integral_neg
  rw [h.S_eq t ht, h.E_eq t ht, h.I_eq t ht]
  linarith

/-- **Trajectories from the simplex stay in the simplex.** Under `Params.Valid`, for an admissible
input and a trajectory with `S(0), E(0), I(0) ≥ 0` and `S(0) + E(0) + I(0) ≤ 1`, at every
`t ≥ 0` the proportions `S(t)`, `E(t)` and `I(t)` lie in `[0, 1]` and `S(t) + E(t) + I(t) ≤ 1`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.1
(the solution remains in `[0, 1]³`). -/
theorem IsSolution.mem_simplex (hp : p.Valid) (hu : IsAdmissible p β γ)
    (h : IsSolution p β γ S E I) (hS0 : 0 ≤ S 0) (hE0 : 0 ≤ E 0) (hI0 : 0 ≤ I 0)
    (hsum : S 0 + E 0 + I 0 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    S t ∈ Icc 0 1 ∧ E t ∈ Icc 0 1 ∧ I t ∈ Icc 0 1 ∧ S t + E t + I t ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := h.nonneg hp hu hS0 hE0 hI0 ht
  have htot := h.total_eq hp hu ht
  have hint : 0 ≤ ∫ r in (0 : ℝ)..t, γ r * I r :=
    intervalIntegral.integral_nonneg ht fun r hr =>
      mul_nonneg (gamma_nonneg hp hu r) (h.nonneg hp hu hS0 hE0 hI0 hr.1).2.2
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨h3, by linarith⟩, by linarith⟩

/-- **Robust invariance of the box.** Under `Params.Valid`, for every admissible input and every
trajectory with `(S(0), E(0), I(0)) ∈ 𝕏_M`, `(S(t), E(t), I(t)) ∈ 𝕏_M` for every `t ≥ 0`; in
particular `I(t) ≤ I_max` throughout.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.2,
Lemma 1, assertion 2 (the first statement). -/
theorem IsSolution.mem_box (hp : p.Valid) (hu : IsAdmissible p β γ)
    (h : IsSolution p β γ S E I) (hx : (S 0, E 0, I 0) ∈ box p) {t : ℝ} (ht : 0 ≤ t) :
    (S t, E t, I t) ∈ box p := by
  simp only [box, stateSet, Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨⟨⟨hS0, -⟩, ⟨hE0, -⟩, ⟨hI0, -⟩, hIm0, hsum0⟩, hSb0, hEb0⟩ := hx
  have hbn : 0 < p.betaNom := hp.betaMin_pos.trans hp.betaMin_lt
  have hSle : ∀ r, 0 ≤ r → S r ≤ p.gammaNom / p.betaNom := fun r hr =>
    (h.antitoneOn_S hp hu hS0 hE0 hI0 (show (0 : ℝ) ∈ Ici 0 from le_rfl) hr hr).trans hSb0
  have hK : 0 ≤ p.gammaNom + p.eta := add_nonneg hp.gammaNom_pos.le hp.eta_pos.le
  have hbe : p.betaNom * (p.gammaNom / p.betaNom) = p.gammaNom := by field_simp
  have hex : p.eta * (p.gammaNom * p.iMax / p.eta) = p.gammaNom * p.iMax := by
    field_simp [hp.eta_pos.ne']
  have key : ∀ i : Fin 2, 0 ≤ (![fun r => p.gammaNom * p.iMax / p.eta - E r,
      fun r => p.iMax - I r] : Fin 2 → ℝ → ℝ) i t := by
    intro i
    refine MathlibExt.Analysis.ODE.nonneg_of_integral_eq
      (y := ![fun r => p.gammaNom * p.iMax / p.eta - E r, fun r => p.iMax - I r])
      (f := ![fun s => -(β s * S s * I s - p.eta * E s), fun s => -(p.eta * E s - γ s * I s)])
      hK ?_ ?_ ?_ ?_ ?_ i ⟨ht, le_rfl⟩
    · intro j; fin_cases j
      exacts [continuousOn_const.sub (h.cE t), continuousOn_const.sub (h.cI t)]
    · intro j; fin_cases j
      · change 0 ≤ p.gammaNom * p.iMax / p.eta - E 0
        linarith
      · change 0 ≤ p.iMax - I 0
        linarith
    · intro j; fin_cases j
      exacts [(h.int_fE hp hu t).neg, (h.int_fI hp hu t).neg]
    · intro j s hs; fin_cases j
      · change p.gammaNom * p.iMax / p.eta - E s = (p.gammaNom * p.iMax / p.eta - E 0) +
          ∫ r in (0 : ℝ)..s, -(β r * S r * I r - p.eta * E r)
        rw [intervalIntegral.integral_neg, h.E_eq s hs.1]
        ring
      · change p.iMax - I s = (p.iMax - I 0) + ∫ r in (0 : ℝ)..s, -(p.eta * E r - γ r * I r)
        rw [intervalIntegral.integral_neg, h.I_eq s hs.1]
        ring
    · intro j r hr hneg
      have hsum : (∑ k : Fin 2, max (-(![fun r => p.gammaNom * p.iMax / p.eta - E r,
          fun r => p.iMax - I r] : Fin 2 → ℝ → ℝ) k r) 0) =
          max (-(p.gammaNom * p.iMax / p.eta - E r)) 0 + max (-(p.iMax - I r)) 0 := by
        simp [Fin.sum_univ_two]
      rw [hsum]
      obtain ⟨hSr, hEr, hIr⟩ := h.nonneg hp hu hS0 hE0 hI0 hr.1
      have ha := le_max_right (-(p.gammaNom * p.iMax / p.eta - E r)) 0
      have hb := le_max_right (-(p.iMax - I r)) 0
      fin_cases j
      · change p.gammaNom * p.iMax / p.eta - E r < 0 at hneg
        change _ ≤ -(β r * S r * I r - p.eta * E r)
        have h1 : β r * S r * I r ≤ p.gammaNom * I r := by
          have : β r * S r ≤ p.betaNom * (p.gammaNom / p.betaNom) :=
            mul_le_mul (hu.beta_mem r).2 (hSle r hr.1) hSr hbn.le
          rw [hbe] at this
          exact mul_le_mul_of_nonneg_right this hIr
        have h2 : p.gammaNom * p.iMax ≤ p.eta * E r := by
          rw [← hex]
          exact mul_le_mul_of_nonneg_left (by linarith) hp.eta_pos.le
        have h3 : -(p.gammaNom * max (-(p.iMax - I r)) 0) ≤ p.gammaNom * (p.iMax - I r) := by
          nlinarith [le_max_left (-(p.iMax - I r)) 0, hp.gammaNom_pos]
        nlinarith [mul_nonneg hp.gammaNom_pos.le ha, mul_nonneg hp.eta_pos.le ha,
          mul_nonneg hp.eta_pos.le hb]
      · change p.iMax - I r < 0 at hneg
        change _ ≤ -(p.eta * E r - γ r * I r)
        have h1 : p.gammaNom * p.iMax ≤ γ r * I r :=
          mul_le_mul (hu.gamma_mem r).1 (by linarith) hp.iMax_pos.le (gamma_nonneg hp hu r)
        have h2 : -(p.eta * max (-(p.gammaNom * p.iMax / p.eta - E r)) 0) ≤
            p.eta * (p.gammaNom * p.iMax / p.eta - E r) := by
          nlinarith [le_max_left (-(p.gammaNom * p.iMax / p.eta - E r)) 0, hp.eta_pos]
        nlinarith [mul_nonneg hp.gammaNom_pos.le ha, mul_nonneg hp.gammaNom_pos.le hb,
          mul_nonneg hp.eta_pos.le hb]
  obtain ⟨hS1, hE1, hI1, hsum1⟩ := h.mem_simplex hp hu hS0 hE0 hI0 hsum0 ht
  have hk0 := key 0
  have hk1 := key 1
  change 0 ≤ p.gammaNom * p.iMax / p.eta - E t at hk0
  change 0 ≤ p.iMax - I t at hk1
  exact ⟨⟨hS1, hE1, hI1, by linarith, hsum1⟩, hSle t ht, by linarith⟩

/-- **The box lies in the admissible set.** Under `Params.Valid`, `𝕏_M ⊆ 𝒜`: from every state of
`𝕏_M` the nominal input `(β_nom, γ_nom)` has a trajectory, and it stays in `𝕏_M ⊆ 𝕏`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.2,
Lemma 1, assertion 2 (`𝕏_M ⊆ 𝒜`). -/
theorem box_subset_admissibleSet (hp : p.Valid) : box p ⊆ admissibleSet p := by
  rintro ⟨s, e, i⟩ hx
  have hx' := hx
  simp only [box, stateSet, Set.mem_ofPred_eq] at hx'
  obtain ⟨⟨⟨hs0, -⟩, ⟨he0, -⟩, ⟨hi0, -⟩, -, hsum⟩, -, -⟩ := hx'
  have hbn : 0 < p.betaNom := hp.betaMin_pos.trans hp.betaMin_lt
  obtain ⟨S, E, I, R, hsol, hS, hE, hI, -, -⟩ :=
    MathlibExt.Biology.Epidemiology.SEIR.exists_isSolution_simplex (β := p.betaNom)
      (σ := p.eta) (γ := p.gammaNom) (N := 1) hbn.le hp.eta_pos.le hp.gammaNom_pos.le one_pos
      hs0 he0 hi0 (by linarith : (0 : ℝ) ≤ 1 - s - e - i) (by ring)
  have hc : ∀ F F' : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt F (F' t) t) → ContinuousOn F (Ici 0) :=
    fun F F' hF t ht => (hF t ht).continuousAt.continuousWithinAt
  have hSc := hc _ _ hsol.hasDerivAt_susceptible
  have hEc := hc _ _ hsol.hasDerivAt_exposed
  have hIc := hc _ _ hsol.hasDerivAt_infected
  have hFTC : ∀ F F' : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt F (F' t) t) →
      ContinuousOn F' (Ici 0) → ∀ t, 0 ≤ t → F t = F 0 + ∫ r in (0 : ℝ)..t, F' r := by
    intro F F' hF hF' t ht
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := F') (a := 0) (b := t)
      (fun x hx => hF x (by rw [uIcc_of_le ht] at hx; exact hx.1))
      ((hF'.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
    linarith
  have hsol' : IsSolution p (fun _ => p.betaNom) (fun _ => p.gammaNom) S E I := by
    refine ⟨hSc, hEc, hIc, ?_, ?_, ?_⟩
    · exact hFTC S (fun r => -(p.betaNom * S r * I r))
        (fun t ht => by simpa using hsol.hasDerivAt_susceptible t ht) (by fun_prop)
    · exact hFTC E (fun r => p.betaNom * S r * I r - p.eta * E r)
        (fun t ht => by simpa using hsol.hasDerivAt_exposed t ht) (by fun_prop)
    · exact hFTC I (fun r => p.eta * E r - p.gammaNom * I r)
        (fun t ht => hsol.hasDerivAt_infected t ht) (by fun_prop)
  have h0 : (S 0, E 0, I 0) = (s, e, i) := by rw [hS, hE, hI]
  refine ⟨hx.1, fun _ => p.betaNom, fun _ => p.gammaNom, S, E, I, isAdmissible_nominal hp,
    hsol', h0, fun t ht => ?_⟩
  exact (hsol'.mem_box hp (isAdmissible_nominal hp) (h0 ▸ hx) ht).1

end Invariance

/-! ### Long-time behaviour -/

section Limits

variable {p : Params} {β γ S E I : ℝ → ℝ}

private theorem exists_tendsto_of_antitoneOn {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0))
    (hb : ∀ t, 0 ≤ t → 0 ≤ f t) : ∃ L, Tendsto f atTop (𝓝 L) ∧ ∀ t, 0 ≤ t → L ≤ f t := by
  have hmax : ∀ t : ℝ, max t 0 ∈ Ici (0 : ℝ) := fun t => le_max_right t 0
  have hlim : Tendsto f atTop (𝓝 (⨅ t, f (max t 0))) :=
    (tendsto_atTop_ciInf (f := fun t => f (max t 0))
      (fun a b hab => hf (hmax a) (hmax b) (max_le_max hab le_rfl))
      ⟨0, by rintro _ ⟨t, rfl⟩; exact hb _ (hmax t)⟩).congr'
      (eventually_atTop.2 ⟨0, fun t ht => by simp only [max_eq_left ht]⟩)
  exact ⟨_, hlim, fun t ht => le_of_tendsto hlim
    (eventually_atTop.2 ⟨t, fun τ hτ => hf ht (ht.trans hτ) hτ⟩)⟩

/-- **Integral bound on the infected classes.** Under `Params.Valid`, for an admissible input and
a trajectory with `S(0), E(0), I(0) ≥ 0` and `S(0) + E(0) + I(0) ≤ 1`,
`∫₀ᵗ (E + I) ≤ 1 / η + 1 / γ_nom` for every `t ≥ 0`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Appendix A
(proof of Lemma 2, the bounds on `∫ x₂` and `∫ x₃`). -/
theorem IsSolution.integral_le (hp : p.Valid) (hu : IsAdmissible p β γ)
    (h : IsSolution p β γ S E I) (hS0 : 0 ≤ S 0) (hE0 : 0 ≤ E 0) (hI0 : 0 ≤ I 0)
    (hsum : S 0 + E 0 + I 0 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..t, (E r + I r) ≤ 1 / p.eta + 1 / p.gammaNom := by
  have hi : ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 t) → IntervalIntegrable g volume 0 t :=
    fun g hg => (hg.mono_set (uIcc_subset_Icc ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩)).intervalIntegrable
  obtain ⟨hSt, hEt, hIt⟩ := h.nonneg hp hu hS0 hE0 hI0 ht
  have hEi : IntervalIntegrable E volume 0 t := hi _ (h.cE t).integrableOn_Icc
  have hIi : IntervalIntegrable I volume 0 t := hi _ (h.cI t).integrableOn_Icc
  -- the infectious class
  have hγI : p.gammaNom * ∫ r in (0 : ℝ)..t, I r ≤ ∫ r in (0 : ℝ)..t, γ r * I r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht (hIi.const_mul _) (hi _ (h.int_rem hp hu t))
      fun r hr => ?_
    exact mul_le_mul_of_nonneg_right (hu.gamma_mem r).1 (h.nonneg hp hu hS0 hE0 hI0 hr.1).2.2
  have htot := h.total_eq hp hu ht
  have hI1 : p.gammaNom * ∫ r in (0 : ℝ)..t, I r ≤ 1 := by linarith
  -- the exposed class
  have hE1 : p.eta * ∫ r in (0 : ℝ)..t, E r ≤ 1 := by
    have h1 := h.E_eq t ht
    have h2 := h.S_eq t ht
    rw [intervalIntegral.integral_sub (hi _ (h.int_inf hp hu t)) (hi _ (h.int_E t)),
      intervalIntegral.integral_const_mul] at h1
    rw [intervalIntegral.integral_neg] at h2
    linarith
  have hEle : ∫ r in (0 : ℝ)..t, E r ≤ 1 / p.eta := by
    rw [le_div_iff₀ hp.eta_pos]; linarith
  have hIle : ∫ r in (0 : ℝ)..t, I r ≤ 1 / p.gammaNom := by
    rw [le_div_iff₀ hp.gammaNom_pos]; linarith
  rw [intervalIntegral.integral_add hEi hIi]
  linarith

/-- **Limits of trajectories.** Under `Params.Valid`, for an admissible input and a trajectory with
`S(0), E(0), I(0) ≥ 0` and `S(0) + E(0) + I(0) ≤ 1`, there is `S_∞` with `S(t) → S_∞` and
`S_∞ ≤ S(t)` for every `t ≥ 0`, and `E(t) → 0`, `I(t) → 0` as `t → ∞`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.2,
proof of Lemma 1, item 1 (the limits exist and `x₂, x₃ → 0` for every feasible input). -/
theorem IsSolution.tendsto (hp : p.Valid) (hu : IsAdmissible p β γ)
    (h : IsSolution p β γ S E I) (hS0 : 0 ≤ S 0) (hE0 : 0 ≤ E 0) (hI0 : 0 ≤ I 0)
    (hsum : S 0 + E 0 + I 0 ≤ 1) :
    ∃ Sinf, Tendsto S atTop (𝓝 Sinf) ∧ (∀ t, 0 ≤ t → Sinf ≤ S t) ∧
      Tendsto E atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) := by
  have hnn := fun t (ht : 0 ≤ t) => h.nonneg hp hu hS0 hE0 hI0 ht
  obtain ⟨Sinf, hSl, hSle⟩ := exists_tendsto_of_antitoneOn (h.antitoneOn_S hp hu hS0 hE0 hI0)
    fun t ht => (hnn t ht).1
  have hWanti : AntitoneOn (fun t => S t + E t + I t) (Ici 0) := by
    intro s hs t ht hst
    change S t + E t + I t ≤ S s + E s + I s
    rw [h.total_eq hp hu hs, h.total_eq hp hu ht]
    have hint : IntervalIntegrable (fun r => γ r * I r) volume 0 t :=
      ((h.int_rem hp hu t).mono_set (uIcc_subset_Icc ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩)).intervalIntegrable
    have := intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) hs hst
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr =>
        mul_nonneg (gamma_nonneg hp hu r) (hnn r hr.1.le).2.2)) hint
    linarith
  obtain ⟨Winf, hWl, -⟩ := exists_tendsto_of_antitoneOn hWanti fun t ht => by
    have := hnn t ht; linarith
  have hEI : Tendsto (fun t => E t + I t) atTop (𝓝 (Winf - Sinf)) :=
    (hWl.sub hSl).congr fun t => by ring
  have hL0 : 0 ≤ Winf - Sinf := ge_of_tendsto hEI
    (eventually_atTop.2 ⟨0, fun t ht => add_nonneg (hnn t ht).2.1 (hnn t ht).2.2⟩)
  have hL : Winf - Sinf = 0 := by
    by_contra hne
    have hpos : 0 < Winf - Sinf := lt_of_le_of_ne hL0 (Ne.symm hne)
    obtain ⟨t0, ht0⟩ := eventually_atTop.1 (hEI.eventually (lt_mem_nhds (half_lt_self hpos)))
    set a := max t0 0 with ha
    set B := 1 / p.eta + 1 / p.gammaNom with hB
    set t := a + 2 * B / (Winf - Sinf) + 1 with htdef
    have hB0 : 0 ≤ B := by
      have := hp.eta_pos; have := hp.gammaNom_pos; positivity
    have ha0 : 0 ≤ a := le_max_right _ _
    have hat : a ≤ t := by
      have : 0 ≤ 2 * B / (Winf - Sinf) := by positivity
      linarith
    have ht : 0 ≤ t := ha0.trans hat
    have hint : ∀ x y, 0 ≤ x → x ≤ t → 0 ≤ y → y ≤ t →
        IntervalIntegrable (fun r => E r + I r) volume x y := fun x y hx hxt hy hyt =>
      (((h.cE t).add (h.cI t)).integrableOn_Icc.mono_set
        (uIcc_subset_Icc ⟨hx, hxt⟩ ⟨hy, hyt⟩)).intervalIntegrable
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 a le_rfl ht ha0 hat)
      (hint a t ha0 hat ht le_rfl)
    have h0a : 0 ≤ ∫ r in (0 : ℝ)..a, (E r + I r) :=
      intervalIntegral.integral_nonneg ha0 fun r hr => add_nonneg (hnn r hr.1).2.1 (hnn r hr.1).2.2
    have hat' : ∫ r in a..t, (Winf - Sinf) / 2 ≤ ∫ r in a..t, (E r + I r) :=
      intervalIntegral.integral_mono_on hat intervalIntegrable_const (hint a t ha0 hat ht le_rfl)
        fun r hr => (ht0 r ((le_max_left _ _).trans hr.1)).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hat'
    have hbound := h.integral_le hp hu hS0 hE0 hI0 hsum ht
    have : (t - a) * ((Winf - Sinf) / 2) = B + (Winf - Sinf) / 2 := by
      rw [htdef]; field_simp; ring
    linarith
  rw [hL] at hEI
  refine ⟨Sinf, hSl, hSle, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEI ?_ ?_
    · exact eventually_atTop.2 ⟨0, fun t ht => (hnn t ht).2.1⟩
    · exact eventually_atTop.2 ⟨0, fun t ht => by have := (hnn t ht).2.2; linarith⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEI ?_ ?_
    · exact eventually_atTop.2 ⟨0, fun t ht => (hnn t ht).2.2⟩
    · exact eventually_atTop.2 ⟨0, fun t ht => by have := (hnn t ht).2.1; linarith⟩

/-- The infected total `E + I` gains `∫₀ᵗ (β S - γ) I`. -/
private theorem IsSolution.infected_eq (hp : p.Valid) (hu : IsAdmissible p β γ)
    (h : IsSolution p β γ S E I) {t : ℝ} (ht : 0 ≤ t) :
    E t + I t = E 0 + I 0 + ∫ r in (0 : ℝ)..t, (β r * S r - γ r) * I r := by
  have hi : ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 t) → IntervalIntegrable g volume 0 t :=
    fun g hg => (hg.mono_set (uIcc_subset_Icc ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩)).intervalIntegrable
  have h1 := intervalIntegral.integral_add (hi _ (h.int_fE hp hu t)) (hi _ (h.int_fI hp hu t))
  have h2 : ∫ r in (0 : ℝ)..t, ((β r * S r * I r - p.eta * E r) + (p.eta * E r - γ r * I r)) =
      ∫ r in (0 : ℝ)..t, (β r * S r - γ r) * I r := by
    congr 1; funext r; ring
  rw [h.E_eq t ht, h.I_eq t ht]
  linarith

/-- **Terminal susceptible level under an initial infection.** Under `Params.Valid`, for an
admissible input and a trajectory with `S(0), E(0), I(0) ≥ 0`, `S(0) + E(0) + I(0) ≤ 1` and
`E(0) + I(0) > 0`, if `S(t) → S_∞` then `S_∞ ≤ γ_max / β_min`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.2,
Lemma 1, assertion 1, and item 1 of its proof (the sign of `(x₂ + x₃)'`). -/
theorem IsSolution.limit_le_of_pos (hp : p.Valid) (hu : IsAdmissible p β γ)
    (h : IsSolution p β γ S E I) (hS0 : 0 ≤ S 0) (hE0 : 0 ≤ E 0) (hI0 : 0 ≤ I 0)
    (hsum : S 0 + E 0 + I 0 ≤ 1) (hpos : 0 < E 0 + I 0) {Sinf : ℝ}
    (hlim : Tendsto S atTop (𝓝 Sinf)) : Sinf ≤ p.gammaMax / p.betaMin := by
  obtain ⟨Sinf', hl', hle', hE, hI⟩ := h.tendsto hp hu hS0 hE0 hI0 hsum
  have hS : Sinf = Sinf' := tendsto_nhds_unique hlim hl'
  subst hS
  by_contra hgt
  have hgt' : p.gammaMax < p.betaMin * Sinf := by
    have := lt_of_not_ge hgt
    rwa [div_lt_iff₀ hp.betaMin_pos, mul_comm] at this
  have hSinf0 : 0 ≤ Sinf := ge_of_tendsto hl'
    (eventually_atTop.2 ⟨0, fun t ht => (h.nonneg hp hu hS0 hE0 hI0 ht).1⟩)
  have hge : ∀ t, 0 ≤ t → E 0 + I 0 ≤ E t + I t := by
    intro t ht
    rw [h.infected_eq hp hu ht]
    have : 0 ≤ ∫ r in (0 : ℝ)..t, (β r * S r - γ r) * I r := by
      refine intervalIntegral.integral_nonneg ht fun r hr => ?_
      obtain ⟨hSr, -, hIr⟩ := h.nonneg hp hu hS0 hE0 hI0 hr.1
      have h1 : p.betaMin * Sinf ≤ β r * S r :=
        mul_le_mul (hu.beta_mem r).1 (hle' r hr.1) hSinf0 (beta_nonneg hp hu r)
      have h2 : γ r ≤ p.gammaMax := (hu.gamma_mem r).2
      exact mul_nonneg (by linarith) hIr
    linarith
  have hlim0 : Tendsto (fun t => E t + I t) atTop (𝓝 0) := by simpa using hE.add hI
  have := ge_of_tendsto hlim0 (eventually_atTop.2 ⟨0, hge⟩)
  linarith

end Limits

/-! ### The admissible set and the box -/

section Sets

variable {p : Params} {β γ S E I : ℝ → ℝ}

/-- **Eradication from the admissible set.** Under `Params.Valid`, for every state
`x = (S⁰, E⁰, I⁰) ∈ 𝒜` with `E⁰ + I⁰ > 0` there are an admissible input and a trajectory from `x`
that stays in `𝕏` for every `t ≥ 0` and satisfies `S(t) → S_∞` with `S_∞ ≤ γ_max / β_min`,
`E(t) → 0` and `I(t) → 0`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.2,
Lemma 1, assertion 1. -/
theorem exists_tendsto_of_mem_admissibleSet (hp : p.Valid) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ admissibleSet p) (hpos : 0 < x.2.1 + x.2.2) :
    ∃ β γ S E I : ℝ → ℝ, IsAdmissible p β γ ∧ IsSolution p β γ S E I ∧ (S 0, E 0, I 0) = x ∧
      (∀ t, 0 ≤ t → (S t, E t, I t) ∈ stateSet p) ∧
      (∃ Sinf, Tendsto S atTop (𝓝 Sinf) ∧ Sinf ≤ p.gammaMax / p.betaMin) ∧
      Tendsto E atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) := by
  obtain ⟨-, β, γ, S, E, I, hu, h, h0, hX⟩ := hx
  have hX0 := hX 0 le_rfl
  simp only [stateSet, Set.mem_ofPred_eq] at hX0
  obtain ⟨⟨hS0, -⟩, ⟨hE0, -⟩, ⟨hI0, -⟩, -, hsum⟩ := hX0
  subst h0
  obtain ⟨Sinf, hl, -, hE, hI⟩ := h.tendsto hp hu hS0 hE0 hI0 hsum
  exact ⟨β, γ, S, E, I, hu, h, rfl, hX,
    ⟨Sinf, hl, h.limit_le_of_pos hp hu hS0 hE0 hI0 hsum hpos hl⟩, hE, hI⟩

/-- **Terminal susceptible level in the box.** Under `Params.Valid`, for every admissible input
and every trajectory with `(S(0), E(0), I(0)) ∈ 𝕏_M`, if `S(t) → S_∞` then
`S_∞ ≤ γ_nom / β_nom`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.2,
Lemma 1, assertion 2 (the bound on `lim x₁`). -/
theorem IsSolution.limit_le_of_mem_box (hp : p.Valid) (hu : IsAdmissible p β γ)
    (h : IsSolution p β γ S E I) (hx : (S 0, E 0, I 0) ∈ box p) {Sinf : ℝ}
    (hlim : Tendsto S atTop (𝓝 Sinf)) : Sinf ≤ p.gammaNom / p.betaNom :=
  le_of_tendsto hlim (eventually_atTop.2 ⟨0, fun _ ht => (h.mem_box hp hu hx ht).2.1⟩)

private theorem IsSolution.int_infected (hp : p.Valid) (hu : IsAdmissible p β γ)
    (h : IsSolution p β γ S E I) (T : ℝ) :
    IntegrableOn (fun r => (β r * S r - γ r) * I r) (Icc 0 T) :=
  ((h.int_inf hp hu T).sub (h.int_rem hp hu T)).congr_fun
    (fun r _ => by simp only [Pi.sub_apply]; ring) measurableSet_Icc

/-- **Exponential decay in the box.** Under `Params.Valid`, for every admissible input and every
trajectory with `(S(0), E(0), I(0)) ∈ 𝕏_M`, there are constants `C` and `κ > 0`, depending on the
trajectory, with `E(t) + I(t) ≤ C e^{-κ t}` for every `t ≥ 0`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.2,
Lemma 1, assertion 2, and item 2 of its proof (exponential decay of `x₂` and `x₃`). -/
theorem IsSolution.exists_exp_decay_of_mem_box (hp : p.Valid) (hu : IsAdmissible p β γ)
    (h : IsSolution p β γ S E I) (hx : (S 0, E 0, I 0) ∈ box p) :
    ∃ C κ : ℝ, 0 < κ ∧ ∀ t, 0 ≤ t → E t + I t ≤ C * exp (-κ * t) := by
  have hx' := hx
  simp only [box, stateSet, Set.mem_ofPred_eq] at hx'
  obtain ⟨⟨⟨hS0, -⟩, ⟨hE0, -⟩, ⟨hI0, -⟩, -, hsum0⟩, -, -⟩ := hx'
  have hbn : 0 < p.betaNom := hp.betaMin_pos.trans hp.betaMin_lt
  set sb := p.gammaNom / p.betaNom with hsb
  have hsb0 : 0 < sb := div_pos hp.gammaNom_pos hbn
  have hbe : p.betaNom * sb = p.gammaNom := by rw [hsb]; field_simp
  have hnn := fun t (ht : 0 ≤ t) => h.nonneg hp hu hS0 hE0 hI0 ht
  have hSle : ∀ r, 0 ≤ r → S r ≤ sb := fun r hr => (h.mem_box hp hu hx hr).2.1
  have hiI : ∀ x y T, 0 ≤ x → x ≤ T → 0 ≤ y → y ≤ T →
      IntervalIntegrable (fun r => (β r * S r - γ r) * I r) volume x y :=
    fun x y T hx hxT hy hyT =>
      ((h.int_infected hp hu T).mono_set (uIcc_subset_Icc ⟨hx, hxT⟩ ⟨hy, hyT⟩)).intervalIntegrable
  -- the infected total is nonincreasing in the box
  have hdec : ∀ s t, 0 ≤ s → s ≤ t → E t + I t ≤ E s + I s := by
    intro s t hs hst
    have ht := hs.trans hst
    rw [h.infected_eq hp hu ht, h.infected_eq hp hu hs,
      ← intervalIntegral.integral_add_adjacent_intervals (hiI 0 s t le_rfl ht hs hst)
        (hiI s t t hs hst ht le_rfl)]
    have : ∫ r in s..t, (β r * S r - γ r) * I r ≤ ∫ r in s..t, (0 : ℝ) := by
      refine intervalIntegral.integral_mono_on hst (hiI s t t hs hst ht le_rfl)
        intervalIntegrable_const fun r hr => ?_
      have hr0 : 0 ≤ r := hs.trans hr.1
      have h1 : β r * S r ≤ p.betaNom * sb :=
        mul_le_mul (hu.beta_mem r).2 (hSle r hr0) (hnn r hr0).1 hbn.le
      have h2 : p.gammaNom ≤ γ r := (hu.gamma_mem r).1
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hnn r hr0).2.2
    rw [intervalIntegral.integral_zero] at this
    linarith
  by_cases h0 : E 0 + I 0 = 0
  · refine ⟨0, 1, one_pos, fun t ht => ?_⟩
    have := hdec 0 t le_rfl ht
    rw [zero_mul]
    linarith
  have hpos : 0 < E 0 + I 0 := lt_of_le_of_ne (add_nonneg hE0 hI0) (Ne.symm h0)
  obtain ⟨Sinf, hl, hle, -, -⟩ := h.tendsto hp hu hS0 hE0 hI0 hsum0
  -- the susceptible proportion ends strictly below `γ_nom / β_nom`
  have hlt : Sinf < sb := by
    by_contra hge
    have hge := le_of_not_gt hge
    have hSeq : ∀ r, 0 ≤ r → S r = sb := fun r hr =>
      le_antisymm (hSle r hr) (hge.trans (hle r hr))
    have hI : ∀ r, 0 ≤ r → I r = 0 := by
      intro r hr
      by_contra hne
      have hIpos : 0 < I r := lt_of_le_of_ne (hnn r hr).2.2 (Ne.symm hne)
      have hT : 0 < r + 1 := by linarith
      have hS_eq := h.S_eq (r + 1) hT.le
      rw [hSeq (r + 1) hT.le, hSeq 0 le_rfl, intervalIntegral.integral_neg] at hS_eq
      have h2 : 0 < ∫ s in (0 : ℝ)..(r + 1), I s :=
        intervalIntegral.integral_pos hT (h.cI (r + 1)) (fun x hx => (hnn x hx.1.le).2.2)
          ⟨r, ⟨hr, by linarith⟩, hIpos⟩
      have h3 : ∫ s in (0 : ℝ)..(r + 1), p.betaMin * sb * I s ≤
          ∫ s in (0 : ℝ)..(r + 1), β s * S s * I s := by
        refine intervalIntegral.integral_mono_on hT.le
          ((((h.cI (r + 1)).integrableOn_Icc).mono_set
            (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩)).intervalIntegrable.const_mul _)
          (((h.int_inf hp hu (r + 1)).mono_set
            (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩)).intervalIntegrable) fun x hx => ?_
        rw [hSeq x hx.1]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hu.beta_mem x).1 hsb0.le) (hnn x hx.1).2.2
      rw [intervalIntegral.integral_const_mul] at h3
      have := mul_pos (mul_pos hp.betaMin_pos hsb0) h2
      linarith
    have hE : ∀ r, 0 ≤ r → E r = 0 := by
      intro r hr
      by_contra hne
      have hEpos : 0 < E r := lt_of_le_of_ne (hnn r hr).2.1 (Ne.symm hne)
      have hT : 0 < r + 1 := by linarith
      have hI_eq := h.I_eq (r + 1) hT.le
      rw [hI (r + 1) hT.le, hI 0 le_rfl] at hI_eq
      have hcongr : ∫ s in (0 : ℝ)..(r + 1), (p.eta * E s - γ s * I s) =
          ∫ s in (0 : ℝ)..(r + 1), p.eta * E s := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hT.le] at hx
        simp only [hI x hx.1, mul_zero, sub_zero]
      rw [hcongr, intervalIntegral.integral_const_mul] at hI_eq
      have h2 : 0 < ∫ s in (0 : ℝ)..(r + 1), E s :=
        intervalIntegral.integral_pos hT (h.cE (r + 1)) (fun x hx => (hnn x hx.1.le).2.1)
          ⟨r, ⟨hr, by linarith⟩, hEpos⟩
      have := mul_pos hp.eta_pos h2
      linarith
    have := hE 0 le_rfl
    have := hI 0 le_rfl
    linarith
  -- a time after which `S` stays strictly below `γ_nom / β_nom`
  obtain ⟨t1', ht1'⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hlt))
  set t1 := max t1' 0 with ht1def
  have ht10 : 0 ≤ t1 := le_max_right _ _
  have hS1 : S t1 < sb := ht1' t1 (le_max_left _ _)
  set s1 := S t1 with hs1def
  have hs10 : 0 ≤ s1 := (hnn t1 ht10).1
  have hratio : s1 / sb < 1 := (div_lt_one hsb0).2 hS1
  have hratio0 : 0 ≤ s1 / sb := div_nonneg hs10 hsb0.le
  set k := (s1 / sb + 1) / 2 with hkdef
  have hk1 : k < 1 := by rw [hkdef]; linarith
  have hkpos : 0 < k := by rw [hkdef]; linarith
  have hks : s1 < k * sb := by
    have : s1 / sb < k := by rw [hkdef]; linarith
    rwa [div_lt_iff₀ hsb0] at this
  have hgap : 0 < p.gammaNom - p.betaNom * s1 / k := by
    rw [sub_pos, div_lt_iff₀ hkpos, ← hbe]
    nlinarith
  set κ := min (p.eta * (1 - k)) (p.gammaNom - p.betaNom * s1 / k) with hκdef
  have hκ : 0 < κ := lt_min (mul_pos hp.eta_pos (by linarith)) hgap
  have hκ1 : κ ≤ p.eta * (1 - k) := min_le_left _ _
  have hκ2 : κ ≤ p.gammaNom - p.betaNom * s1 / k := min_le_right _ _
  have hκ2' : k * κ ≤ k * p.gammaNom - p.betaNom * s1 := by
    have := mul_le_mul_of_nonneg_left hκ2 hkpos.le
    rw [mul_sub, mul_div_cancel₀ _ hkpos.ne'] at this
    linarith
  -- the Lyapunov function `E + k I` decays at rate `κ` after `t1`
  have hV : ∀ t, t1 ≤ t → E t + k * I t ≤ (E t1 + k * I t1) * exp (-κ * (t - t1)) := by
    intro t ht
    have ht0 : 0 ≤ t := ht10.trans ht
    have hsub : Icc t1 t ⊆ Icc 0 t := Icc_subset_Icc_left ht10
    have hcont : ContinuousOn (fun r => E r + k * I r) (Icc 0 t) := by
      have := h.cE t
      have := h.cI t
      fun_prop
    refine MathlibExt.Analysis.ODE.le_mul_exp_of_integral_eq (a := t1) (b := t)
      (y := fun r => E r + k * I r)
      (f := fun r => (β r * S r * I r - p.eta * E r) + k * (p.eta * E r - γ r * I r)) hκ.le
      (hcont.mono hsub)
      (((h.int_fE hp hu t).add ((h.int_fI hp hu t).const_mul k)).mono_set hsub) ?_ ?_
      ⟨ht, le_rfl⟩
    · intro s hs
      have hs0 : 0 ≤ s := ht10.trans hs.1
      have hiE : IntervalIntegrable (fun r => β r * S r * I r - p.eta * E r) volume t1 s :=
        ((h.int_fE hp hu t).mono_set (uIcc_subset_Icc ⟨ht10, ht⟩ (hsub hs))).intervalIntegrable
      have hiI' : IntervalIntegrable (fun r => p.eta * E r - γ r * I r) volume t1 s :=
        ((h.int_fI hp hu t).mono_set (uIcc_subset_Icc ⟨ht10, ht⟩ (hsub hs))).intervalIntegrable
      rw [intervalIntegral.integral_add hiE (hiI'.const_mul k),
        intervalIntegral.integral_const_mul,
        ← sub_eq_integral h.E_eq (h.int_fE hp hu) ht10 hs.1,
        ← sub_eq_integral h.I_eq (h.int_fI hp hu) ht10 hs.1]
      ring
    · intro r hr
      have hr0 : 0 ≤ r := ht10.trans hr.1
      obtain ⟨hSr, hEr, hIr⟩ := hnn r hr0
      have hSr1 : S r ≤ s1 :=
        h.antitoneOn_S hp hu hS0 hE0 hI0 (show t1 ∈ Ici 0 from ht10) (show r ∈ Ici 0 from hr0)
          hr.1
      have h1 : β r * S r ≤ p.betaNom * s1 := mul_le_mul (hu.beta_mem r).2 hSr1 hSr hbn.le
      have h2 : k * p.gammaNom ≤ k * γ r := mul_le_mul_of_nonneg_left (hu.gamma_mem r).1 hkpos.le
      have h3 : (β r * S r - k * γ r) * I r ≤ -(k * κ) * I r :=
        mul_le_mul_of_nonneg_right (by linarith) hIr
      have h4 : -(p.eta * (1 - k)) * E r ≤ -κ * E r :=
        mul_le_mul_of_nonneg_right (by linarith) hEr
      calc (β r * S r * I r - p.eta * E r) + k * (p.eta * E r - γ r * I r)
          = -(p.eta * (1 - k)) * E r + (β r * S r - k * γ r) * I r := by ring
        _ ≤ -κ * E r + -(k * κ) * I r := add_le_add h4 h3
        _ = -κ * (E r + k * I r) := by ring
  set V1 := E t1 + k * I t1 with hV1
  refine ⟨max (V1 / k) (E 0 + I 0) * exp (κ * t1), κ, hκ, fun t ht => ?_⟩
  have hM0 : 0 ≤ max (V1 / k) (E 0 + I 0) := (add_nonneg hE0 hI0).trans (le_max_right _ _)
  rcases le_total t t1 with htt | htt
  · have h1 := hdec 0 t le_rfl ht
    have h2 : 1 ≤ exp (κ * t1) * exp (-κ * t) := by
      rw [← exp_add]
      exact one_le_exp (by nlinarith)
    calc E t + I t ≤ E 0 + I 0 := h1
      _ ≤ (E 0 + I 0) * (exp (κ * t1) * exp (-κ * t)) :=
        le_mul_of_one_le_right (add_nonneg hE0 hI0) h2
      _ ≤ max (V1 / k) (E 0 + I 0) * (exp (κ * t1) * exp (-κ * t)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = max (V1 / k) (E 0 + I 0) * exp (κ * t1) * exp (-κ * t) := by ring
  · have h1 := hV t htt
    obtain ⟨-, hEt, hIt⟩ := hnn t ht
    have hEI : E t + I t ≤ (E t + k * I t) / k := by
      rw [le_div_iff₀ hkpos]
      nlinarith
    have hexp : exp (-κ * (t - t1)) = exp (κ * t1) * exp (-κ * t) := by
      rw [← exp_add]; ring_nf
    calc E t + I t ≤ (E t + k * I t) / k := hEI
      _ ≤ V1 * exp (-κ * (t - t1)) / k := div_le_div_of_nonneg_right h1 hkpos.le
      _ = V1 / k * exp (κ * t1) * exp (-κ * t) := by rw [hexp]; ring
      _ ≤ max (V1 / k) (E 0 + I 0) * exp (κ * t1) * exp (-κ * t) := by
        gcongr
        exact le_max_left _ _

end Sets

/-! ### Exponential lower bounds -/

section Lower

variable {p : Params} {β γ S E I : ℝ → ℝ}

/-- **Lower bounds on the infected classes.** Under `Params.Valid`, for an admissible input and a
trajectory with `S(0), E(0), I(0) ≥ 0`, `E(t) ≥ E(0) e^{-η t}` and
`I(t) ≥ I(0) e^{-γ_max t}` for every `t ≥ 0`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 3.3,
proof of Theorem 1 (`ẋ₂ ≥ -η x₂`, `ẋ₃ ≥ -γ_max x₃` and Grönwall's lemma). -/
theorem IsSolution.exposed_infected_ge (hp : p.Valid) (hu : IsAdmissible p β γ)
    (h : IsSolution p β γ S E I) (hS0 : 0 ≤ S 0) (hE0 : 0 ≤ E 0) (hI0 : 0 ≤ I 0) {t : ℝ}
    (ht : 0 ≤ t) : E 0 * exp (-p.eta * t) ≤ E t ∧ I 0 * exp (-p.gammaMax * t) ≤ I t := by
  have hnn := fun r (hr : 0 ≤ r) => h.nonneg hp hu hS0 hE0 hI0 hr
  have hT : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  constructor
  · have := MathlibExt.Analysis.ODE.le_mul_exp_of_integral_eq (y := fun r => -E r)
      (f := fun r => -(β r * S r * I r - p.eta * E r)) hp.eta_pos.le (h.cE t).neg
      (h.int_fE hp hu t).neg (fun s hs => by
        rw [intervalIntegral.integral_neg, h.E_eq s hs.1]
        ring) (fun r hr => by
        obtain ⟨hSr, -, hIr⟩ := hnn r hr.1
        have := mul_nonneg (mul_nonneg (beta_nonneg hp hu r) hSr) hIr
        linarith) hT
    simp only [sub_zero] at this
    linarith
  · have := MathlibExt.Analysis.ODE.le_mul_exp_of_integral_eq (y := fun r => -I r)
      (f := fun r => -(p.eta * E r - γ r * I r))
      (hp.gammaNom_pos.trans hp.gammaNom_lt).le (h.cI t).neg
      (h.int_fI hp hu t).neg (fun s hs => by
        rw [intervalIntegral.integral_neg, h.I_eq s hs.1]
        ring) (fun r hr => by
        obtain ⟨-, hEr, hIr⟩ := hnn r hr.1
        have h1 : γ r * I r ≤ p.gammaMax * I r :=
          mul_le_mul_of_nonneg_right (hu.gamma_mem r).2 hIr
        have h2 := mul_nonneg hp.eta_pos.le hEr
        linarith) hT
    simp only [sub_zero] at this
    linarith

end Lower

/-! ### Stage cost -/

section Cost

variable {p : Params} {S E I : ℝ → ℝ}

/-- **Least stage cost.** Under `Params.Valid` and for `λ ≤ 1`, the least value of `ℓ(x, u)` over
the input box `u ∈ [β_min, β_nom] × [γ_nom, γ_max]` is `ℓ*(x) = λ (E² + I²)`, attained at
`u = u_nom`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 3.1
(the function `ℓ*` after (6)). -/
theorem isLeast_stageCost (hp : p.Valid) {lam : ℝ} (hlam : lam ≤ 1) (x : ℝ × ℝ × ℝ) :
    IsLeast (stageCost p lam x '' (Icc p.betaMin p.betaNom ×ˢ Icc p.gammaNom p.gammaMax))
      (lam * (x.2.1 ^ 2 + x.2.2 ^ 2)) := by
  refine ⟨⟨(p.betaNom, p.gammaNom),
    ⟨⟨hp.betaMin_lt.le, le_rfl⟩, ⟨le_rfl, hp.gammaNom_lt.le⟩⟩, by simp [stageCost]⟩, ?_⟩
  rintro _ ⟨u, -, rfl⟩
  simp only [stageCost]
  have : 0 ≤ (1 - lam) * ((u.1 - p.betaNom) ^ 2 + (u.2 - p.gammaNom) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- **Nominal cost is bounded.** Under `Params.Valid` and for `λ ≥ 0`, along every trajectory of
the nominal input with `S(0), E(0), I(0) ≥ 0` and `S(0) + E(0) + I(0) ≤ 1`,
`∫₀ᵀ ℓ((S, E, I)(t), u_nom) dt ≤ λ (1 / η + 1 / γ_nom)` for every `T ≥ 0`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 3.3,
Lemma 2, and Appendix A (its proof). -/
theorem IsSolution.integral_stageCost_nominal_le (hp : p.Valid) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : IsSolution p (fun _ => p.betaNom) (fun _ => p.gammaNom) S E I) (hS0 : 0 ≤ S 0)
    (hE0 : 0 ≤ E 0) (hI0 : 0 ≤ I 0) (hsum : S 0 + E 0 + I 0 ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, stageCost p lam (S t, E t, I t) (p.betaNom, p.gammaNom) ≤
      lam * (1 / p.eta + 1 / p.gammaNom) := by
  have hu := isAdmissible_nominal hp
  have hint : ∫ t in (0 : ℝ)..T, stageCost p lam (S t, E t, I t) (p.betaNom, p.gammaNom) ≤
      ∫ t in (0 : ℝ)..T, lam * (E t + I t) := by
    refine intervalIntegral.integral_mono_on hT ?_ ?_ fun t ht => ?_
    · refine ContinuousOn.intervalIntegrable_of_Icc hT ?_
      simp only [stageCost, sub_self]
      have := h.cE T
      have := h.cI T
      fun_prop
    · refine ContinuousOn.intervalIntegrable_of_Icc hT ?_
      have := h.cE T
      have := h.cI T
      fun_prop
    · obtain ⟨-, ⟨hE, hE1⟩, ⟨hI, hI1⟩, -⟩ := h.mem_simplex hp hu hS0 hE0 hI0 hsum ht.1
      simp only [stageCost, sub_self]
      have h1 : E t ^ 2 ≤ E t := by nlinarith
      have h2 : I t ^ 2 ≤ I t := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hlam
      have h4 : (1 - lam) * ((0 : ℝ) ^ 2 + 0 ^ 2) = 0 := by norm_num
      linarith
  have := h.integral_le hp hu hS0 hE0 hI0 hsum hT
  rw [intervalIntegral.integral_const_mul] at hint
  nlinarith

end Cost

end Domains.Biology.Epidemiology.ConstrainedSEIRControl
