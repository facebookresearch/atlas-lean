/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Thermodynamics.RelativeActivityPotential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mean ionic activity coefficient, mean ionic molality and mean ionic activity

Let a strong electrolyte solute dissociate completely into $\nu_+$ cations and $\nu_-$ anions
per formula unit, with $\nu = \nu_+ + \nu_-$, and let $\gamma_+$, $\gamma_-$ be the single-ion
molality-basis activity coefficients and $m_+$, $m_-$ the molalities of the two ions. The mean
ionic activity coefficient, mean ionic molality and mean ionic activity are
$\gamma_\pm = (\gamma_+^{\nu_+}\gamma_-^{\nu_-})^{1/\nu}$,
$m_\pm = (m_+^{\nu_+}m_-^{\nu_-})^{1/\nu}$ and $a_\pm = \gamma_\pm m_\pm/m^\circ$, where $m^\circ$
is the standard molality.

## Main definitions

* `meanIonicActivityCoefficient`: the mean ionic activity coefficient $\gamma_\pm$.
* `meanIonicMolality`: the mean ionic molality $m_\pm$.
* `meanIonicActivity`: the mean ionic activity $a_\pm$.

## Main results

* `log_meanIonicActivityCoefficient`: for positive $\gamma_+$ and $\gamma_-$,
  $\ln\gamma_\pm = (\nu_+\ln\gamma_+ + \nu_-\ln\gamma_-)/\nu$.
* `meanIonicMolality_natCast_mul`: for $\nu > 0$ and a solute molality $m_B \ge 0$, the ion
  molalities $m_+ = \nu_+m_B$ and $m_- = \nu_-m_B$ give
  $m_\pm = (\nu_+^{\nu_+}\nu_-^{\nu_-})^{1/\nu}m_B$.
* `chemicalPotential_eq_add_log_meanIonicActivity`: if the charge numbers satisfy
  $\nu_+z_+ + \nu_-z_- = 0$ and the ions' molar electrochemical potentials have the
  standard-pressure form $\mu_i = \mu_i^\circ + RT\ln(\gamma_im_i/m^\circ) + z_iF\phi$ with positive
  $\gamma_i$, $m_i$ and $m^\circ$, then
  $\nu_+\mu_+ + \nu_-\mu_- = \nu_+\mu_+^\circ + \nu_-\mu_-^\circ + \nu RT\ln a_\pm$.
* `relativeActivity_eq_meanIonicActivity_pow`: under the same hypotheses and with $R, T \ne 0$, the
  relative activity of a neutral species with molar potential $\nu_+\mu_+ + \nu_-\mu_-$ and
  standard chemical potential $\nu_+\mu_+^\circ + \nu_-\mu_-^\circ$ is $a_\pm^\nu$.

## Implementation notes

The numbers of ions $\nu_+$, $\nu_-$ are natural numbers and every other quantity is a real
number. The three definitions are total and carry none of the chemical hypotheses (positive
coefficients and molalities, at least one ion per formula unit, electroneutrality): the power with
exponent $1/\nu$ is the real power ($x^0 = 1$, $0^t = 0$ for $t \ne 0$ and
$x^t = |x|^t\cos(\pi t)$ for $x < 0$), and $1/\nu$ and $x/0$ are read as $0$ when the denominator
is $0$. Each result states the hypotheses it uses. The source writes the ions' chemical potentials
and the solute activity with pressure factors; the last two results are at the standard pressure,
where these factors are one. In a solution of several electrolytes that share an ion, $m_+$ and
$m_-$ are the molalities of the ions actually present, which need not be $\nu_+m_B$ and $\nu_-m_B$
for the molality $m_B$ of one of the solutes.

## References

* [H. DeVoe, *Thermodynamics and Chemistry* (§10.1, §10.2 and §10.3)][devoe2022thermochem]
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.MeanIonicActivity

open Domains.Chemistry.Thermodynamics.RelativeActivityPotential

/-- **Mean ionic activity coefficient.** Let a strong electrolyte solute dissociate completely
into $\nu_+$ cations and $\nu_-$ anions per formula unit, with $\nu = \nu_+ + \nu_-$, and let
$\gamma_+$ and $\gamma_-$ be the single-ion molality-basis activity coefficients of the cation and
of the anion. The mean ionic activity coefficient is
$\gamma_\pm = (\gamma_+^{\nu_+}\gamma_-^{\nu_-})^{1/\nu}$.

The definition takes any natural numbers $\nu_+, \nu_-$ and any real numbers $\gamma_+, \gamma_-$.
Every power takes $x^0 = 1$, so $0^0 = 1$; the power with exponent $1/\nu$ is the real power, with
$1/\nu$ read as $0$ when $\nu = 0$, $0^t = 0$ for $t \ne 0$, $x^t = e^{t\ln x}$ for $x > 0$ and
$x^t = |x|^t\cos(\pi t)$ for $x < 0$.

Source: [H. DeVoe, *Thermodynamics and Chemistry*
(§10.3, Eqs. 10.3.7–10.3.8)][devoe2022thermochem], which defines it for the numbers $\nu_+$ and
$\nu_-$ of cations and anions per formula unit of a completely dissociated electrolyte solute. -/
noncomputable def meanIonicActivityCoefficient (νc νa : ℕ) (γc γa : ℝ) : ℝ :=
  (γc ^ νc * γa ^ νa) ^ (1 / (νc + νa : ℝ))

/-- **Mean ionic molality.** Let a solute dissociate completely into $\nu_+$ cations and $\nu_-$
anions per formula unit, with $\nu = \nu_+ + \nu_-$, and let $m_+$ and $m_-$ be the molalities of
the cation and of the anion actually present in the solution. The mean ionic molality is
$m_\pm = (m_+^{\nu_+}m_-^{\nu_-})^{1/\nu}$.

The definition takes any natural numbers $\nu_+, \nu_-$ and any real numbers $m_+, m_-$. Every
power takes $x^0 = 1$, so $0^0 = 1$; the power with exponent $1/\nu$ is the real power, with
$1/\nu$ read as $0$ when $\nu = 0$, $0^t = 0$ for $t \ne 0$, $x^t = e^{t\ln x}$ for $x > 0$ and
$x^t = |x|^t\cos(\pi t)$ for $x < 0$.

Source: introduced here; [H. DeVoe, *Thermodynamics and Chemistry*
(§10.3, Eq. 10.3.8)][devoe2022thermochem] defines the mean ionic activity coefficient by the same
formula. -/
noncomputable def meanIonicMolality (νc νa : ℕ) (mc ma : ℝ) : ℝ :=
  (mc ^ νc * ma ^ νa) ^ (1 / (νc + νa : ℝ))

/-- **Mean ionic activity.** Let a strong electrolyte solute dissociate completely into $\nu_+$
cations and $\nu_-$ anions per formula unit, with $\nu = \nu_+ + \nu_-$; let $\gamma_+$, $\gamma_-$
be the single-ion molality-basis activity coefficients and $m_+$, $m_-$ the molalities of the
cation and of the anion, and let $m^\circ$ be the standard molality. The mean ionic activity is
$a_\pm = \gamma_\pm m_\pm/m^\circ$, where $\gamma_\pm = (\gamma_+^{\nu_+}\gamma_-^{\nu_-})^{1/\nu}$
is the mean ionic activity coefficient and $m_\pm = (m_+^{\nu_+}m_-^{\nu_-})^{1/\nu}$ the mean
ionic molality.

The definition takes any natural numbers $\nu_+, \nu_-$ and any real numbers $\gamma_+$,
$\gamma_-$, $m_+$, $m_-$ and $m^\circ$, with $x/0$ read as $0$. Every power takes $x^0 = 1$, so
$0^0 = 1$; the powers with exponent $1/\nu$ are real powers, with $1/\nu$ read as $0$ when
$\nu = 0$, $0^t = 0$ for $t \ne 0$, $x^t = e^{t\ln x}$ for $x > 0$ and
$x^t = |x|^t\cos(\pi t)$ for $x < 0$.

Source: introduced here, from the mean ionic activity coefficient of [H. DeVoe, *Thermodynamics
and Chemistry* (§10.3, Eq. 10.3.8)][devoe2022thermochem]. -/
noncomputable def meanIonicActivity (νc νa : ℕ) (γc γa mc ma m₀ : ℝ) : ℝ :=
  meanIonicActivityCoefficient νc νa γc γa * meanIonicMolality νc νa mc ma / m₀

-- Positive single-ion activity coefficients give a positive mean ionic activity coefficient.
theorem meanIonicActivityCoefficient_pos (νc νa : ℕ) {γc γa : ℝ} (hγc : 0 < γc)
    (hγa : 0 < γa) : 0 < meanIonicActivityCoefficient νc νa γc γa :=
  Real.rpow_pos_of_pos (mul_pos (pow_pos hγc νc) (pow_pos hγa νa)) _

-- Positive ion molalities give a positive mean ionic molality.
theorem meanIonicMolality_pos (νc νa : ℕ) {mc ma : ℝ} (hmc : 0 < mc) (hma : 0 < ma) :
    0 < meanIonicMolality νc νa mc ma :=
  Real.rpow_pos_of_pos (mul_pos (pow_pos hmc νc) (pow_pos hma νa)) _

-- Positive coefficients, molalities and standard molality give a positive mean ionic activity.
theorem meanIonicActivity_pos (νc νa : ℕ) {γc γa mc ma m₀ : ℝ} (hγc : 0 < γc) (hγa : 0 < γa)
    (hmc : 0 < mc) (hma : 0 < ma) (hm₀ : 0 < m₀) :
    0 < meanIonicActivity νc νa γc γa mc ma m₀ :=
  div_pos (mul_pos (meanIonicActivityCoefficient_pos νc νa hγc hγa)
    (meanIonicMolality_pos νc νa hmc hma)) hm₀

/-- **Logarithm of the mean ionic activity coefficient.** For natural numbers $\nu_+, \nu_-$ with
$\nu = \nu_+ + \nu_-$ and positive real numbers $\gamma_+, \gamma_-$, the mean ionic activity
coefficient $\gamma_\pm = (\gamma_+^{\nu_+}\gamma_-^{\nu_-})^{1/\nu}$ satisfies

$$\ln\gamma_\pm = \frac{\nu_+\ln\gamma_+ + \nu_-\ln\gamma_-}{\nu}.$$

Here $x/0$ is read as $0$, on the right side and in the exponent $1/\nu$ of $\gamma_\pm$.

Source: derived here, from the definition of $\gamma_\pm$ in [H. DeVoe, *Thermodynamics and
Chemistry* (§10.3, Eq. 10.3.8)][devoe2022thermochem]. -/
theorem log_meanIonicActivityCoefficient (νc νa : ℕ) {γc γa : ℝ} (hγc : 0 < γc)
    (hγa : 0 < γa) :
    Real.log (meanIonicActivityCoefficient νc νa γc γa) =
      (νc * Real.log γc + νa * Real.log γa) / (νc + νa) := by
  rw [meanIonicActivityCoefficient, Real.log_rpow (mul_pos (pow_pos hγc νc) (pow_pos hγa νa)),
    Real.log_mul (pow_pos hγc νc).ne' (pow_pos hγa νa).ne', Real.log_pow, Real.log_pow,
    one_div_mul_eq_div]

-- The logarithm of the mean ionic molality is the weighted mean of the logarithms.
theorem log_meanIonicMolality (νc νa : ℕ) {mc ma : ℝ} (hmc : 0 < mc) (hma : 0 < ma) :
    Real.log (meanIonicMolality νc νa mc ma) =
      (νc * Real.log mc + νa * Real.log ma) / (νc + νa) := by
  rw [meanIonicMolality, Real.log_rpow (mul_pos (pow_pos hmc νc) (pow_pos hma νa)),
    Real.log_mul (pow_pos hmc νc).ne' (pow_pos hma νa).ne', Real.log_pow, Real.log_pow,
    one_div_mul_eq_div]

/-- **Mean ionic molality of a single electrolyte.** Let natural numbers $\nu_+$ and $\nu_-$ with
$\nu = \nu_+ + \nu_- > 0$ count the cations and anions per formula unit of a solute of molality
$m_B \ge 0$ that is the only source of these ions, so that the ion molalities are
$m_+ = \nu_+m_B$ and $m_- = \nu_-m_B$. Then the mean ionic molality
$m_\pm = (m_+^{\nu_+}m_-^{\nu_-})^{1/\nu}$ is

$$m_\pm = \left(\nu_+^{\nu_+}\nu_-^{\nu_-}\right)^{1/\nu}m_B,$$

with $0^0 = 1$.

Source: [H. DeVoe, *Thermodynamics and Chemistry* (§10.3, Eq. 10.3.1)][devoe2022thermochem] for
the ion molalities $m_+ = \nu_+m_B$ and $m_- = \nu_-m_B$ of a single electrolyte; the formula for
$m_\pm$ is derived here. -/
theorem meanIonicMolality_natCast_mul {νc νa : ℕ} (hν : νc + νa ≠ 0) {mB : ℝ} (hmB : 0 ≤ mB) :
    meanIonicMolality νc νa (νc * mB) (νa * mB) =
      ((νc : ℝ) ^ νc * (νa : ℝ) ^ νa) ^ (1 / (νc + νa : ℝ)) * mB := by
  rw [meanIonicMolality, mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add,
    Real.mul_rpow (by positivity) (pow_nonneg hmB _), one_div, ← Nat.cast_add,
    Real.pow_rpow_inv_natCast hmB hν]

/-- **Solute chemical potential from the mean ionic activity.** Let a strong electrolyte solute
dissociate completely into $\nu_+$ cations of charge number $z_+$ and $\nu_-$ anions of charge
number $z_-$ per formula unit, where $\nu_+, \nu_-$ are natural numbers, $z_+, z_-$ integers,
$\nu = \nu_+ + \nu_-$ and $\nu_+z_+ + \nu_-z_- = 0$. At the standard pressure, where the pressure
factors are one, let the molar electrochemical potentials of the ions in a phase of inner
potential $\phi$ at temperature $T$, with gas constant $R$ and Faraday constant $F$, be

$$\mu_i = \mu_i^\circ + RT\ln\frac{\gamma_im_i}{m^\circ} + z_iF\phi\quad(i = +, -),$$

where the standard chemical potentials $\mu_+^\circ, \mu_-^\circ$ and $R$, $T$, $F$, $\phi$ are any
real numbers, the single-ion molality-basis activity coefficients $\gamma_+, \gamma_-$ and the ion
molalities $m_+, m_-$ are positive, and the standard molality $m^\circ$ is positive. Then the
chemical potential of the solute, $\mu_B = \nu_+\mu_+ + \nu_-\mu_-$, and its standard value
$\mu_B^\circ = \nu_+\mu_+^\circ + \nu_-\mu_-^\circ$ satisfy

$$\mu_B = \mu_B^\circ + \nu RT\ln a_\pm,$$

where $a_\pm = \gamma_\pm m_\pm/m^\circ$ is the mean ionic activity, with
$\gamma_\pm = (\gamma_+^{\nu_+}\gamma_-^{\nu_-})^{1/\nu}$ and
$m_\pm = (m_+^{\nu_+}m_-^{\nu_-})^{1/\nu}$, the exponent $1/\nu$ being read as $0$ when $\nu = 0$.

Source: [H. DeVoe, *Thermodynamics and Chemistry* (§10.1, Eqs. 10.1.15–10.1.16; §10.3,
Eqs. 10.3.3–10.3.5, 10.3.11 and 10.3.16)][devoe2022thermochem], where $\nu_+\mu_+ + \nu_-\mu_-$ is
the chemical potential of the solute and $\nu_+\mu_+^\circ + \nu_-\mu_-^\circ$ its standard chemical
potential, and the ions' potentials are written with pressure factors; the form with $a_\pm$ is
derived here. -/
theorem chemicalPotential_eq_add_log_meanIonicActivity (μc₀ μa₀ R T F φ : ℝ) {νc νa : ℕ}
    {zc za : ℤ} {γc γa mc ma m₀ : ℝ} (hz : (νc : ℤ) * zc + νa * za = 0) (hγc : 0 < γc)
    (hγa : 0 < γa) (hmc : 0 < mc) (hma : 0 < ma) (hm₀ : 0 < m₀) :
    νc * electrochemicalPotential μc₀ R T F zc φ (γc * mc / m₀) +
        νa * electrochemicalPotential μa₀ R T F za φ (γa * ma / m₀) =
      νc * μc₀ + νa * μa₀ +
        (νc + νa) * (R * T) * Real.log (meanIonicActivity νc νa γc γa mc ma m₀) := by
  have hz' : (νc : ℝ) * zc + νa * za = 0 := by exact_mod_cast hz
  have hγ := meanIonicActivityCoefficient_pos νc νa hγc hγa
  have hm := meanIonicMolality_pos νc νa hmc hma
  have hlog : ((νc : ℝ) + νa) * Real.log (meanIonicActivity νc νa γc γa mc ma m₀) =
      νc * Real.log (γc * mc / m₀) + νa * Real.log (γa * ma / m₀) := by
    rw [meanIonicActivity, Real.log_div (mul_pos hγ hm).ne' hm₀.ne', Real.log_mul hγ.ne' hm.ne',
      log_meanIonicActivityCoefficient νc νa hγc hγa, log_meanIonicMolality νc νa hmc hma,
      Real.log_div (mul_pos hγc hmc).ne' hm₀.ne', Real.log_mul hγc.ne' hmc.ne',
      Real.log_div (mul_pos hγa hma).ne' hm₀.ne', Real.log_mul hγa.ne' hma.ne']
    rcases eq_or_ne ((νc : ℝ) + νa) 0 with hν | hν
    · have h₀ := Nat.cast_nonneg (α := ℝ) νc
      have h₁ := Nat.cast_nonneg (α := ℝ) νa
      have hc : (νc : ℝ) = 0 := by linarith
      have ha : (νa : ℝ) = 0 := by linarith
      simp [hc, ha]
    · field_simp
      ring
  unfold electrochemicalPotential
  unfold MathlibExt.Biology.Biophysics.MembraneCable.electrochemicalPotential
  linear_combination (-(R * T)) * hlog + (F * φ) * hz'

/-- **Solute activity as a power of the mean ionic activity.** Let a strong electrolyte solute
dissociate completely into $\nu_+$ cations of charge number $z_+$ and $\nu_-$ anions of charge
number $z_-$ per formula unit, where $\nu_+, \nu_-$ are natural numbers, $z_+, z_-$ integers,
$\nu = \nu_+ + \nu_-$ and $\nu_+z_+ + \nu_-z_- = 0$. At the standard pressure, where the pressure
factors are one, let the molar electrochemical potentials of the ions in a phase of inner
potential $\phi$ at temperature $T$, with gas constant $R$ and Faraday constant $F$, be

$$\mu_i = \mu_i^\circ + RT\ln\frac{\gamma_im_i}{m^\circ} + z_iF\phi\quad(i = +, -),$$

where $R$ and $T$ are nonzero, the standard chemical potentials $\mu_+^\circ, \mu_-^\circ$ and $F$,
$\phi$ are any real numbers, the single-ion molality-basis activity coefficients
$\gamma_+, \gamma_-$ and the ion molalities $m_+, m_-$ are positive, and the standard molality
$m^\circ$ is positive. Then the relative activity
$a_B = \exp\big((\mu_B - \mu_B^\circ)/(RT)\big)$ of the solute, a neutral species (charge number
$0$) with chemical potential $\mu_B = \nu_+\mu_+ + \nu_-\mu_-$ and standard chemical potential
$\mu_B^\circ = \nu_+\mu_+^\circ + \nu_-\mu_-^\circ$, is

$$a_B = a_\pm^{\nu},$$

where $a_\pm = \gamma_\pm m_\pm/m^\circ$ is the mean ionic activity, with
$\gamma_\pm = (\gamma_+^{\nu_+}\gamma_-^{\nu_-})^{1/\nu}$ and
$m_\pm = (m_+^{\nu_+}m_-^{\nu_-})^{1/\nu}$, the exponent $1/\nu$ being read as $0$ when $\nu = 0$.

Source: [H. DeVoe, *Thermodynamics and Chemistry* (§10.2, Eq. 10.2.9;
§10.3, Eq. 10.3.16)][devoe2022thermochem], which defines the solute activity $a_B$ by
$\mu_B = \mu_B^\circ + RT\ln a_B$ and writes it with the pressure factor of the solute, which is
one at the standard pressure; the form with $a_\pm$ is derived here. -/
theorem relativeActivity_eq_meanIonicActivity_pow (μc₀ μa₀ F φ : ℝ) {R T : ℝ} {νc νa : ℕ}
    {zc za : ℤ} {γc γa mc ma m₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0)
    (hz : (νc : ℤ) * zc + νa * za = 0) (hγc : 0 < γc) (hγa : 0 < γa) (hmc : 0 < mc)
    (hma : 0 < ma) (hm₀ : 0 < m₀) :
    relativeActivity
        (νc * electrochemicalPotential μc₀ R T F zc φ (γc * mc / m₀) +
          νa * electrochemicalPotential μa₀ R T F za φ (γa * ma / m₀))
        (νc * μc₀ + νa * μa₀) R T F 0 φ =
      meanIonicActivity νc νa γc γa mc ma m₀ ^ (νc + νa) := by
  have ha := meanIonicActivity_pos νc νa hγc hγa hmc hma hm₀
  rw [relativeActivity,
    chemicalPotential_eq_add_log_meanIonicActivity μc₀ μa₀ R T F φ hz hγc hγa hmc hma hm₀,
    ← Real.exp_log (pow_pos ha (νc + νa)), Real.log_pow]
  congr 1
  field_simp
  push_cast
  ring

end Domains.Chemistry.Thermodynamics.MeanIonicActivity
