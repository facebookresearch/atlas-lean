/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.MembraneCable
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Ion equations of a pump–leak model of neuronal chloride homeostasis

The solution predicate of the single-compartment sodium, potassium and chloride equations with a
sodium–potassium pump, a potassium–chloride cotransporter and a prescribed cell volume.
-/

@[expose] public section

namespace WantedExt.Biology.IonEquationsWanted

open MathlibExt.Biology.Biophysics.MembraneCable

/-- The right-hand sides of the sodium, potassium and chloride equations, with dilution by a
prescribed cell volume (equations (1)–(6) of Düsterwald et al., eLife 7, e39575 (2018)). The
arguments are the bath concentrations `Na_o`, `K_o`, `Cl_o`, the specific membrane capacitance
`C_m`, the constants `F`, `R`, `T`, the pump-rate constant `P`, the leak conductances `gNa`,
`gK`, `gCl`, the KCC2 conductance `gKCC2`, the mean impermeant charge `z`, the prescribed volume
`w`, area-to-volume ratio `A_m` and impermeant-anion concentration `X_i`, the time `t` and the
intracellular concentrations `Na`, `K`, `Cl`. With the Nernst potentials `E_Na`, `E_K` of
valence `1` and `E_Cl` of valence `-1` (`nernstPotential`),
`V_m = F (Na + K - Cl + z X_i(t)) / (C_m A_m(t))`, the pump rate `J_p = P (Na / Na_o)³`, the
KCC2 flux `J_KCC2 = gKCC2 (E_K - E_Cl)` and the dilution factor `w'(t) / w(t)`, the three
components are
`-(A_m(t) / F) (gNa (V_m - E_Na) + 3 J_p) - (w'(t) / w(t)) Na`,
`-(A_m(t) / F) (gK (V_m - E_K) - 2 J_p - J_KCC2) - (w'(t) / w(t)) K` and
`(A_m(t) / F) (gCl (V_m - E_Cl) + J_KCC2) - (w'(t) / w(t)) Cl`.
Here `w'(t)` is `deriv w t`, which is `0` where `w` is not differentiable, a quotient by `0` is `0`,
and the logarithm in the Nernst potentials is `log |u|` with `log 0 = 0`. -/
noncomputable def concentrationRates
    (Na_o K_o Cl_o C_m F R T P gNa gK gCl gKCC2 z : ℝ)
    (w A_m X_i : ℝ → ℝ) (t Na K Cl : ℝ) : ℝ × ℝ × ℝ :=
  let ENa := nernstPotential R T 1 F Na Na_o
  let EK := nernstPotential R T 1 F K K_o
  let ECl := nernstPotential R T (-1) F Cl Cl_o
  let Vm := F * (Na + K - Cl + z * X_i t) / (C_m * A_m t)
  let Jp := P * (Na / Na_o) ^ 3
  let JKCC2 := gKCC2 * (EK - ECl)
  let dilution := deriv w t / w t
  (-(A_m t / F) * (gNa * (Vm - ENa) + 3 * Jp) - dilution * Na,
    -(A_m t / F) * (gK * (Vm - EK) - 2 * Jp - JKCC2) - dilution * K,
    (A_m t / F) * (gCl * (Vm - ECl) + JKCC2) - dilution * Cl)

/-- The solution predicate for the single-compartment neuronal pump–leak ion equations in a
fixed-composition bath, with a sodium–potassium pump and potassium–chloride cotransporter,
on an initial time interval. The bath concentrations, `C_m`, `F`, `R`, `T`, `P` and the
conductances are positive, `w` is positive and continuously differentiable, `A_m` is positive
and continuous, and `X_i` is continuous.

`IsSolution Na K Cl τ` holds exactly when `τ` is an end time strictly after `t₀` (possibly `⊤`), the
initial concentrations are positive, the three concentrations stay positive on the whole interval
`[t₀, τ)`, and they satisfy the three concentration ODEs, with right-hand sides
`concentrationRates`, at every time of `[t₀, τ)`. The derivative at `t₀` is taken within
`Set.Ici t₀`, hence one-sided, so nothing before the initial time is constrained.

Volume `w`, membrane area-to-volume ratio `A_m` and impermeant-anion concentration `X_i` are
prescribed independently. The mean charge `z` is unrestricted; no positivity or conservation
condition on `X_i` or coupled volume equation is imposed. This specifies a model without an
existence, uniqueness or positivity-preservation claim.

Source: K. M. Düsterwald et al., "Biophysical models reveal the relative importance of transporter
proteins and impermeant anions in chloride homeostasis", eLife 7, e39575 (2018),
https://doi.org/10.7554/eLife.39575; published edition deposited as PMC6200395,
Materials and methods, single-compartment model, equations (1)–(6). -/
@[nolint unusedArguments defsWithUnderscore]
public def ion_equations
    (Na_o K_o Cl_o C_m F R T P gNa gK gCl gKCC2 z : ℝ)
    (w A_m X_i : ℝ → ℝ) (t₀ : ℝ)
    (hw : ContDiff ℝ 1 w) (hw_pos : ∀ t, 0 < w t)
    (hA_m : Continuous A_m) (hA_m_pos : ∀ t, 0 < A_m t)
    (hX_i : Continuous X_i)
    (hNa_o : 0 < Na_o) (hK_o : 0 < K_o) (hCl_o : 0 < Cl_o)
    (hC_m : 0 < C_m) (hF : 0 < F) (hR : 0 < R) (hT : 0 < T) (hP : 0 < P)
    (hgNa : 0 < gNa) (hgK : 0 < gK) (hgCl : 0 < gCl) (hgKCC2 : 0 < gKCC2) :
    { IsSolution : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → WithTop ℝ → Prop //
      ∀ (Na K Cl : ℝ → ℝ) (τ : WithTop ℝ), IsSolution Na K Cl τ ↔
        ((t₀ : WithTop ℝ) < τ) ∧
        (0 < Na t₀ ∧ 0 < K t₀ ∧ 0 < Cl t₀) ∧
        (∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < τ →
          0 < Na t ∧ 0 < K t ∧ 0 < Cl t) ∧
        ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < τ →
          let rates := concentrationRates Na_o K_o Cl_o C_m F R T P gNa gK gCl gKCC2 z
            w A_m X_i t (Na t) (K t) (Cl t)
          HasDerivWithinAt Na rates.1 (Set.Ici t₀) t ∧
            HasDerivWithinAt K rates.2.1 (Set.Ici t₀) t ∧
            HasDerivWithinAt Cl rates.2.2 (Set.Ici t₀) t } :=
  ⟨_, fun _ _ _ _ => Iff.rfl⟩

end WantedExt.Biology.IonEquationsWanted
