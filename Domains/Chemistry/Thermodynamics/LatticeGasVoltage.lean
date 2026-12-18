/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds

/-!
# Lattice-gas electrode voltage

The open-circuit voltage of an intercalation electrode whose host is the regular solution of
`Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation` is `V(x) = V₀ - μ(x)/e`, where
`μ` is the relative chemical potential `chemPot`, `e` is the charge of the inserted ion and `V₀`
is a reference voltage. For the ideal lattice gas (`Ω = 0`) with `e > 0`, `k_B > 0` and `T > 0`,
this voltage is `V₀ - (k_B T/e) log(x/(1-x))` on `(0,1)`, a smooth strictly decreasing bijection
from `(0,1)` onto `ℝ` with value `V₀` at half filling, whose inverse is the Fermi function
`1/(1 + exp(e(V - V₀)/(k_B T)))`.

## Main definitions and results

* `openCircuitVoltage`: the voltage `V₀ - μ(x)/e` of the regular-solution electrode.
* `idealLatticeGas_openCircuitVoltage`: for `Ω = 0`, `e > 0`, `k_B > 0` and `T > 0`, the
  logarithmic formula, smoothness and strict decrease on `(0,1)`, the bijection onto `ℝ`, the
  value `V₀` at half filling, the Fermi-function inverse in its exponential and `tanh` forms,
  and the antisymmetry about half filling.

## References

* [MIT Student and M. Z. Bazant, *Lecture 11: Reconstitution electrodes*, 10.626
  Electrochemical Energy Systems (Eqs. (2) and (4))][bazant2011reconstitution]
* [MIT Student and M. Z. Bazant, *Ideal solution model, linear sweep voltammetry*, 10.626
  Electrochemical Energy Systems, Lecture 14 (p. 2)][bazant2014idealsolution]
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.LatticeGasVoltage

open Set Real
open Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation
open scoped ContDiff

/-- **Open-circuit voltage of a regular-solution intercalation electrode.** For a reference
voltage $V_0$, a charge $e$, an interaction energy $\Omega$, a Boltzmann constant $k_B$, a
temperature $T$ and a filling fraction $x$, all real, the voltage is $V(x) = V_0 - \mu(x)/e$,
where $\mu(x) = \Omega (1 - 2x) + k_B T \log(x/(1-x))$ is the relative chemical potential of the
regular-solution host. Divisions by zero are read as $0$, $\log 0$ as $0$ and $\log t$ as
$\log |t|$ for $t < 0$, so the formula is defined for all real arguments; the physical setting is
$e > 0$, $k_B > 0$, $T > 0$ and $0 < x < 1$.

Source: [MIT Student and M. Z. Bazant, *Lecture 11: Reconstitution electrodes*, 10.626
Electrochemical Energy Systems (Eqs. (2) and (4))][bazant2011reconstitution], for the regular
solution of particles and vacancies. -/
noncomputable def openCircuitVoltage (V₀ e Ω k_B T x : ℝ) : ℝ :=
  V₀ - chemPot Ω k_B T x / e

/-- **Ideal lattice-gas voltage: logarithmic form, Fermi-function inverse and antisymmetry.**
Let $e > 0$, $k_B > 0$, $T > 0$ and $V_0$ be real numbers, and let $V(x) = V_0 - \mu(x)/e$ be the
open-circuit voltage of the regular-solution electrode with interaction energy $\Omega = 0$, so
that $\mu(x) = k_B T \log(x/(1-x))$. Then:

1. $V(x) = V_0 - \frac{k_B T}{e} \log \frac{x}{1-x}$ for $0 < x < 1$;
2. $V$ is infinitely differentiable on $(0,1)$;
3. $V$ is strictly decreasing on $(0,1)$;
4. $V$ maps $(0,1)$ bijectively onto $\mathbb R$;
5. $V(1/2) = V_0$;
6. the Fermi function $f(W) = 1/(1 + \exp(e(W - V_0)/(k_B T)))$ maps $\mathbb R$ into $(0,1)$,
   $f(V(x)) = x$ for $0 < x < 1$, $V(f(W)) = W$ for every real $W$, and
   $f(W) = \frac12 \left(1 - \tanh \frac{e(W - V_0)}{2 k_B T}\right)$ for every real $W$;
7. $V(1 - x) - V_0 = -(V(x) - V_0)$ for $0 < x < 1$.

Source: [MIT Student and M. Z. Bazant, *Ideal solution model, linear sweep voltammetry*, 10.626
Electrochemical Energy Systems, Lecture 14 (p. 2)][bazant2014idealsolution] gives the formula of
item 1 and the $\tanh$ form of the inverse in item 6, for the ideal solution model with the
activities of the other reactants equal to $1$; the other items are derived here. -/
theorem idealLatticeGas_openCircuitVoltage {V₀ e k_B T : ℝ} (he : 0 < e) (hk : 0 < k_B)
    (hT : 0 < T) :
    (∀ x ∈ Ioo (0 : ℝ) 1,
      openCircuitVoltage V₀ e 0 k_B T x = V₀ - k_B * T / e * log (x / (1 - x))) ∧
    ContDiffOn ℝ ∞ (openCircuitVoltage V₀ e 0 k_B T) (Ioo 0 1) ∧
    StrictAntiOn (openCircuitVoltage V₀ e 0 k_B T) (Ioo 0 1) ∧
    BijOn (openCircuitVoltage V₀ e 0 k_B T) (Ioo 0 1) univ ∧
    openCircuitVoltage V₀ e 0 k_B T (1 / 2) = V₀ ∧
    MapsTo (fun W ↦ 1 / (1 + exp (e * (W - V₀) / (k_B * T)))) univ (Ioo 0 1) ∧
    InvOn (fun W ↦ 1 / (1 + exp (e * (W - V₀) / (k_B * T))))
      (openCircuitVoltage V₀ e 0 k_B T) (Ioo 0 1) univ ∧
    (∀ W : ℝ, 1 / (1 + exp (e * (W - V₀) / (k_B * T))) =
      1 / 2 * (1 - tanh (e * (W - V₀) / (2 * k_B * T)))) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1,
      openCircuitVoltage V₀ e 0 k_B T (1 - x) - V₀ =
        -(openCircuitVoltage V₀ e 0 k_B T x - V₀) := by
  have hkT : 0 < k_B * T := mul_pos hk hT
  set V := openCircuitVoltage V₀ e 0 k_B T with hV
  set f : ℝ → ℝ := fun W ↦ 1 / (1 + exp (e * (W - V₀) / (k_B * T))) with hf
  -- The Fermi function takes values in `(0, 1)`.
  have hmaps : MapsTo f univ (Ioo 0 1) := fun W _ ↦ by
    have hE := exp_pos (e * (W - V₀) / (k_B * T))
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  -- On `(0, 1)` the Fermi function undoes the voltage, through the ideal activity `x/(1-x)`.
  have hleft : LeftInvOn f V (Ioo 0 1) := fun x hx ↦ by
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hexp : exp (e * (V x - V₀) / (k_B * T)) = (1 - x) / x := by
      have h := ideal_activity hkT hx
      have harg : e * (V x - V₀) / (k_B * T) = -(chemPot 0 k_B T x / (k_B * T)) := by
        simp only [hV, openCircuitVoltage]
        field_simp
        ring
      rw [harg, exp_neg, h, inv_div]
    have hx0 : x ≠ 0 := hx.1.ne'
    simp only [hf, hexp]
    field_simp
    ring
  -- Every voltage is attained, at the filling the Fermi function gives.
  have hright : RightInvOn f V univ := fun W _ ↦ by
    set E := exp (e * (W - V₀) / (k_B * T)) with hE
    have hE0 : 0 < E := exp_pos _
    have hratio : f W / (1 - f W) = E⁻¹ := by
      simp only [hf]
      field_simp
      ring
    simp only [hV, openCircuitVoltage, chemPot_ideal, hratio, log_inv, hE, log_exp]
    field_simp
    ring
  have hinv : InvOn f V (Ioo 0 1) univ := ⟨hleft, hright⟩
  refine ⟨fun x _ ↦ ?_, ?_, ?_, hinv.bijOn (mapsTo_univ _ _) hmaps, ?_, hmaps, hinv,
    fun W ↦ ?_, fun x _ ↦ ?_⟩
  · simp only [hV, openCircuitVoltage, chemPot_ideal]
    ring
  · have hlog : ContDiffOn ℝ ∞ (fun x : ℝ ↦ log (x / (1 - x))) (Ioo 0 1) := by
      refine ContDiffOn.log ?_ fun x hx ↦ (div_pos hx.1 (sub_pos.mpr hx.2)).ne'
      exact contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id)
        fun x hx ↦ (sub_pos.mpr hx.2).ne'
    have hμ : ContDiffOn ℝ ∞ (chemPot 0 k_B T) (Ioo 0 1) := by
      have : chemPot 0 k_B T = fun x ↦ k_B * T * log (x / (1 - x)) := funext (chemPot_ideal k_B T)
      rw [this]
      exact contDiffOn_const.mul hlog
    exact contDiffOn_const.sub (hμ.div_const e)
  · intro a ha b hb hab
    have h := strictMonoOn_chemPot hkT (by linarith : (0 : ℝ) ≤ 2 * k_B * T) ha hb hab
    simp only [hV, openCircuitVoltage]
    linarith [div_lt_div_of_pos_right h he]
  · simp only [hV, openCircuitVoltage, chemPot_half, zero_div, sub_zero]
  · rw [show e * (W - V₀) / (2 * k_B * T) = e * (W - V₀) / (k_B * T) / 2 by ring, tanh_half_eq,
      exp_neg]
    have hE := exp_pos (e * (W - V₀) / (k_B * T))
    field_simp
    ring
  · simp only [hV, openCircuitVoltage, chemPot_one_sub]
    ring

end Domains.Chemistry.Thermodynamics.LatticeGasVoltage
