/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-phase reduction and sharp-interface conditions of the multiphase tumour model

For two phases, host $H$ and tumour $T$, with one nutrient ($L = 2$, $M = 1$), the multiphase
Cahn–Hilliard–Darcy model of Garcke, Lam, Nürnberg and Sitka is written in the difference
$\tilde\varphi = \varphi_2 - \varphi_1$ and $\tilde\mu = \frac12 (\mu_2 - \mu_1)$. The source's
Section 3 derives, by formally matched asymptotic expansions with $A = \beta/\varepsilon$,
$B = \beta\varepsilon$ and $\varepsilon \to 0$, the multiphase sharp-interface conditions (3.36);
Section 3.3 specializes them to the two-phase conditions (3.38) for the potential
$\Psi = 4 \varphi_1^2 \varphi_2^2$ and the chemical energy
$N = \frac{\chi_\sigma}2 \sigma^2 + 2 \chi_\varphi \sigma \varphi_1$.

This file defines the two-phase potential $\tilde\Psi(s) = \frac14 (1 - s^2)^2$, the reduced
mobility (2.46), the interface profile $\tanh(z / \sqrt 2)$, the surface tension
$\gamma = \int_{-1}^1 \sqrt{2 \tilde\Psi(s)}\,ds$, and the pointwise interface conditions
(3.36) and (3.38) on one-sided traces. It proves the reductions of the potential and the
mobility tensor, the profile equation $\phi'' = \tilde\Psi'(\phi)$ with its limits and
equipartition, $\gamma = 2\sqrt 2 / 3$, and that the conditions (3.36) for these choices give
(3.38). The profile and the value of $\gamma$ are those of the gradient energy
$a = |\nabla\varphi_1|^2 + |\nabla\varphi_2|^2$ of (2.44); the source's Assumption 3.1 takes
$a = \frac12 \sum_i |\nabla\varphi_i|^2$ instead.

Phase index `0` is the host phase $H$ (the source's phase 1) and index `1` the tumour phase $T$
(the source's phase 2); the unit normal points from $H$ into $T$ and a jump is
$[f]^T_H = f_T - f_H$.

## Source

H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, *A multiphase Cahn–Hilliard–Darcy model for tumour
growth with necrosis*, Math. Models Methods Appl. Sci. 28 (2018) 525–577, arXiv:1701.06656.
Equation, assumption and section numbers follow arXiv:1701.06656v1.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy

open Filter Topology
open scoped Matrix

variable {d : ℕ}

/-! ### Two-phase reduction -/

/-- **Two-phase volume fractions.** For $s \in \mathbb R$, the state
$(\varphi_1, \varphi_2) = ((1 - s)/2, (1 + s)/2)$, so that $s = \varphi_2 - \varphi_1$ and
$\varphi_1 + \varphi_2 = 1$; index `0` is the host phase and index `1` the tumour phase.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eq. (2.44). -/
noncomputable def twoPhaseState (s : ℝ) : Fin 2 → ℝ := ![(1 - s) / 2, (1 + s) / 2]

/-- **Product potential of two phases.** $\Psi(\varphi) = 4 \varphi_1^2 \varphi_2^2$ for
$\varphi = (\varphi_1, \varphi_2) \in \mathbb R^2$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
def productPotential (u : Fin 2 → ℝ) : ℝ := 4 * u 0 ^ 2 * u 1 ^ 2

/-- **Two-phase double-well potential.** $\tilde\Psi(s) = \frac14 (1 - s^2)^2$ for
$s \in \mathbb R$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
noncomputable def twoPhasePotential (s : ℝ) : ℝ := (1 - s ^ 2) ^ 2 / 4

/-- **Gradient energy of two phases.** $a(\varphi, \nabla\varphi) = |\nabla\varphi_1|^2
+ |\nabla\varphi_2|^2$, that is $\sum_k G_{1k}^2 + \sum_k G_{2k}^2$ for
$G = \nabla\varphi \in \mathbb R^{2 \times d}$; it does not depend on $\varphi$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eq. (2.44). -/
def twoPhaseGradientEnergy (_u : Fin 2 → ℝ) (G : Fin 2 → Fin d → ℝ) : ℝ :=
  ∑ k, G 0 k ^ 2 + ∑ k, G 1 k ^ 2

/-- **Two-phase chemical free energy.** $N(\varphi, \sigma) = \frac{\chi_\sigma}2 \sigma^2
+ 2 \chi_\varphi \sigma \varphi_1$ for $\varphi = (\varphi_1, \varphi_2)$ and one nutrient
$\sigma$, where $\varphi_1$ is the host fraction.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
noncomputable def twoPhaseChemicalEnergy (χσ χφ : ℝ) (u : Fin 2 → ℝ) (s : Fin 1 → ℝ) : ℝ :=
  χσ / 2 * s 0 ^ 2 + 2 * χφ * s 0 * u 0

/-- **Reduced mobility of two phases.** For bare mobilities $m_1, m_2$,
$m(s) = \frac{4\, m_1(\frac{1 - s}2)\, m_2(\frac{1 + s}2)}
{m_1(\frac{1 - s}2) + m_2(\frac{1 + s}2)}$,
which is $0$ when the denominator vanishes.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eq. (2.46). -/
noncomputable def twoPhaseMobility (m₁ m₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  4 * m₁ ((1 - s) / 2) * m₂ ((1 + s) / 2) / (m₁ ((1 - s) / 2) + m₂ ((1 + s) / 2))

/-- **The product potential reduces to the double well.** For every $s \in \mathbb R$,
$\Psi(\frac{1 - s}2, \frac{1 + s}2) = \tilde\Psi(s)$ for $\Psi = 4 \varphi_1^2 \varphi_2^2$ and
$\tilde\Psi(s) = \frac14 (1 - s^2)^2$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3 and Eq. (2.44). -/
theorem productPotential_twoPhaseState (s : ℝ) :
    productPotential (twoPhaseState s) = twoPhasePotential s := by
  simp only [productPotential, twoPhaseState, twoPhasePotential, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- **Derivative of the double well.** For every $s \in \mathbb R$, $\tilde\Psi$ has derivative
$\tilde\Psi'(s) = s^3 - s$ at $s$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
theorem hasDerivAt_twoPhasePotential (s : ℝ) :
    HasDerivAt twoPhasePotential (s ^ 3 - s) s := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(↑2 * s ^ (2 - 1))) s :=
    (hasDerivAt_pow 2 s).const_sub 1
  have h2 := (h1.pow 2).div_const 4
  convert h2 using 1
  · funext x
    simp [twoPhasePotential, div_eq_mul_inv]
  · norm_num
    ring

/-- **The bare-mobility tensor of two phases.** For bare mobilities $m_1, m_2$ and
$s \in \mathbb R$ with $m_1(\frac{1 - s}2) + m_2(\frac{1 + s}2) \ne 0$, the tensor (2.43) at the
state $(\frac{1 - s}2, \frac{1 + s}2)$ is
$\frac{m(s)}4 \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ for the reduced mobility $m$ of
(2.46).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 2.7, Eqs. (2.43) and (2.46). -/
theorem bareMobilityTensor_twoPhaseState (m₁ m₂ : ℝ → ℝ) (s : ℝ)
    (h : m₁ ((1 - s) / 2) + m₂ ((1 + s) / 2) ≠ 0) :
    bareMobilityTensor ![m₁, m₂] (twoPhaseState s) =
      (twoPhaseMobility m₁ m₂ s / 4) • !![(1 : ℝ), -1; -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bareMobilityTensor, twoPhaseState, twoPhaseMobility, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- **Species derivative of the two-phase chemical energy.** For all $\chi_\sigma, \chi_\varphi$,
$\varphi \in \mathbb R^2$ and $\sigma \in \mathbb R^1$,
$N_{,\sigma}(\varphi, \sigma) = \chi_\sigma \sigma + 2 \chi_\varphi \varphi_1$ for
$N = \frac{\chi_\sigma}2 \sigma^2 + 2 \chi_\varphi \sigma \varphi_1$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
theorem chemSpecies_twoPhaseChemicalEnergy (χσ χφ : ℝ) (u : Fin 2 → ℝ) (s : Fin 1 → ℝ) :
    chemSpecies (twoPhaseChemicalEnergy χσ χφ) u s 0 = χσ * s 0 + 2 * χφ * u 0 := by
  have h1 : HasDerivAt (fun t : ℝ => s 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (s 0)
  have h : HasDerivAt (fun t : ℝ => χσ / 2 * (s 0 + t) ^ 2 + 2 * χφ * (s 0 + t) * u 0)
      (χσ * s 0 + 2 * χφ * u 0) 0 := by
    have := ((h1.pow 2).const_mul (χσ / 2)).add ((h1.const_mul (2 * χφ)).mul_const (u 0))
    convert this using 1
    simp only [add_zero, Nat.cast_ofNat]
    ring
  have hfun : (fun t : ℝ => twoPhaseChemicalEnergy χσ χφ u (s + t • Pi.single 0 1)) =
      fun t : ℝ => χσ / 2 * (s 0 + t) ^ 2 + 2 * χφ * (s 0 + t) * u 0 := by
    funext t
    simp [twoPhaseChemicalEnergy]
  simp only [chemSpecies, MetaMathlibExt.partialDeriv, hfun, h.deriv]

/-! ### The interface profile and the surface tension -/

private theorem hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have heq : Real.sinh / Real.cosh = Real.tanh := by
    funext y; rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
  rw [heq] at h
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

private theorem tanh_eq_one_sub (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hx : 0 < Real.exp x := Real.exp_pos x
  rw [h1, h2]
  field_simp
  ring

/-- **Interface profile.** $\phi(z) = \tanh(z / \sqrt 2)$ for $z \in \mathbb R$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
noncomputable def interfaceProfile (z : ℝ) : ℝ := Real.tanh (z / √2)

/-- **Derivative of the interface profile.** For every $z \in \mathbb R$, the profile
$\phi(z) = \tanh(z / \sqrt 2)$ has derivative $\phi'(z) = (1 - \phi(z)^2) / \sqrt 2$ at $z$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
theorem hasDerivAt_interfaceProfile (z : ℝ) :
    HasDerivAt interfaceProfile ((1 - interfaceProfile z ^ 2) / √2) z := by
  have h := (hasDerivAt_tanh' (z / √2)).comp z ((hasDerivAt_id z).div_const √2)
  convert h using 1
  · funext y
    simp [interfaceProfile, div_eq_mul_inv]
  · simp only [interfaceProfile]
    ring

/-- **The interface profile solves the heteroclinic equation.** For every $z \in \mathbb R$,
the derivative $\phi'$ of $\phi(z) = \tanh(z / \sqrt 2)$ has derivative
$\phi''(z) = \phi(z)^3 - \phi(z) = \tilde\Psi'(\phi(z))$ at $z$, for the double well
$\tilde\Psi(s) = \frac14 (1 - s^2)^2$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
theorem hasDerivAt_deriv_interfaceProfile (z : ℝ) :
    HasDerivAt (deriv interfaceProfile) (interfaceProfile z ^ 3 - interfaceProfile z) z := by
  have hd : deriv interfaceProfile = fun y => (1 - interfaceProfile y ^ 2) / √2 :=
    funext fun y => (hasDerivAt_interfaceProfile y).deriv
  rw [hd]
  have h := (((hasDerivAt_interfaceProfile z).pow 2).const_sub 1).div_const √2
  convert h using 1
  have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs0 : √2 ≠ (0 : ℝ) := by positivity
  field_simp
  linear_combination (interfaceProfile z ^ 3 - interfaceProfile z) * hs2

/-- **The interface profile vanishes at the origin.** $\tanh(0 / \sqrt 2) = 0$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
theorem interfaceProfile_zero : interfaceProfile 0 = 0 := by
  simp [interfaceProfile]

/-- **The interface profile tends to the tumour phase.** $\tanh(z / \sqrt 2) \to 1$ as
$z \to \infty$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
theorem tendsto_interfaceProfile_atTop : Tendsto interfaceProfile atTop (𝓝 1) := by
  have hz : Tendsto (fun z : ℝ => 2 * (z / √2)) atTop atTop :=
    (tendsto_id.atTop_div_const (by positivity)).const_mul_atTop two_pos
  have he : Tendsto (fun z : ℝ => Real.exp (2 * (z / √2)) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (Real.tendsto_exp_atTop.comp hz)
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop he
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simp only [sub_zero] at h'
  refine h'.congr fun z => ?_
  simp only [interfaceProfile, tanh_eq_one_sub]

/-- **The interface profile tends to the host phase.** $\tanh(z / \sqrt 2) \to -1$ as
$z \to -\infty$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
theorem tendsto_interfaceProfile_atBot : Tendsto interfaceProfile atBot (𝓝 (-1)) := by
  have hz : Tendsto (fun z : ℝ => 2 * (z / √2)) atBot atBot :=
    (tendsto_id.atBot_div_const (by positivity)).const_mul_atBot two_pos
  have he : Tendsto (fun z : ℝ => Real.exp (2 * (z / √2)) + 1) atBot (𝓝 (0 + 1)) :=
    (Real.tendsto_exp_atBot.comp hz).add tendsto_const_nhds
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div he (by norm_num)
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  norm_num at h'
  refine h'.congr fun z => ?_
  simp only [interfaceProfile, tanh_eq_one_sub]

/-- **Equipartition of energy along the profile.** For every $z \in \mathbb R$, the profile
$\phi(z) = \tanh(z / \sqrt 2)$ satisfies $\frac12 \phi'(z)^2 = \tilde\Psi(\phi(z))$ for the
double well $\tilde\Psi(s) = \frac14 (1 - s^2)^2$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3 (the computation of $\gamma$); the two-phase form, for the
gradient energy (2.44), of the equipartition identity before Eq. (3.14). -/
theorem deriv_interfaceProfile_sq (z : ℝ) :
    deriv interfaceProfile z ^ 2 / 2 = twoPhasePotential (interfaceProfile z) := by
  rw [(hasDerivAt_interfaceProfile z).deriv, twoPhasePotential, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- **Surface tension of the two-phase model.**
$\gamma = \int_{-1}^1 \sqrt{2 \tilde\Psi(s)}\,ds$ for the double well
$\tilde\Psi(s) = \frac14 (1 - s^2)^2$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3 and Eq. (3.14). -/
noncomputable def surfaceTension : ℝ := ∫ s in (-1 : ℝ)..1, √(2 * twoPhasePotential s)

/-- **Value of the surface tension.** $\int_{-1}^1 \sqrt{2 \tilde\Psi(s)}\,ds = 2\sqrt 2 / 3$
for the double well $\tilde\Psi(s) = \frac14 (1 - s^2)^2$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
theorem surfaceTension_eq : surfaceTension = 2 * √2 / 3 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have heq : Set.EqOn (fun s : ℝ => √(2 * twoPhasePotential s)) (fun s => (1 - s ^ 2) / √2)
      (Set.uIcc (-1) 1) := by
    intro s hs'
    rw [Set.uIcc_of_le (by norm_num)] at hs'
    obtain ⟨h1, h1'⟩ := hs'
    have hnn : 0 ≤ 1 - s ^ 2 := by nlinarith
    have hsq : 2 * twoPhasePotential s = ((1 - s ^ 2) / √2) ^ 2 := by
      rw [twoPhasePotential, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    simp only
    rw [hsq]
    exact Real.sqrt_sq (div_nonneg hnn h2.le)
  rw [surfaceTension, intervalIntegral.integral_congr heq, intervalIntegral.integral_div,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _), integral_one, integral_pow]
  field_simp
  linear_combination (-6 : ℝ) * hs

/-! ### Interface conditions -/

/-- **One-sided traces at an interface point.** The limits, from one bulk phase, of the pressure
$p$, the velocity $v$, the chemical potentials $\mu$, the species densities $\sigma$ and the
gradients $\nabla(\mathbb P\mu)$ and $\nabla N_{,\sigma}$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eqs. (3.9) and (3.36). -/
structure InterfaceTrace (L M d : ℕ) where
  /-- The pressure trace. -/
  p : ℝ
  /-- The velocity trace. -/
  v : Fin d → ℝ
  /-- The chemical potential trace. -/
  μ : Fin L → ℝ
  /-- The species density trace. -/
  σ : Fin M → ℝ
  /-- The trace of `∇(Pμ)`, with entry `(i, k)` the derivative of `(Pμ)ᵢ` in direction `k`. -/
  gradProjChemPot : Fin L → Fin d → ℝ
  /-- The trace of `∇N_σ`, with entry `(m, k)` the derivative of `(N_σ)ₘ` in direction `k`. -/
  gradSpeciesPot : Fin M → Fin d → ℝ

/-- **Multiphase sharp-interface conditions.** At a point of the interface between phase $i$
(side `lo`, where $\varphi = e_i$) and phase $j$ (side `hi`, where $\varphi = e_j$), with unit
normal $\nu$ pointing from phase $i$ into phase $j$, normal velocity $\mathcal V$, mean curvature
$\kappa$, constants $\beta$, $\gamma$, chemical energy $N$ and mobility tensors $C$, $D$; jumps
are $[f] = f_{\mathrm{hi}} - f_{\mathrm{lo}}$, $e_l$ is `Pi.single l 1`, and
$\mathbb P\mu \cdot e_j = (\mathbb P\mu)_j$:

* $[v] \cdot \nu = 0$ and $[p] = \beta \gamma \kappa$;
* $[\mathbb P\mu] = 0$ and $[N_{,\sigma}(\varphi, \sigma)] = 0$;
* $\beta \gamma \kappa = [\mathbb P\mu \cdot \varphi - N(\varphi, \sigma) +
  \sigma \cdot N_{,\sigma}(\varphi, \sigma)]$;
* $(-\mathcal V + v_{\mathrm{lo}} \cdot \nu)(e_j - e_i)
  = [C(\varphi, \sigma)\nabla(\mathbb P\mu)]\,\nu$;
* $(-\mathcal V + v_{\mathrm{lo}} \cdot \nu)[\sigma] = [D(\varphi, \sigma)\nabla N_{,\sigma}]\,\nu$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eqs. (3.36a)–(3.36f). -/
structure IsSharpInterfaceJump {L M : ℕ} (N : (Fin L → ℝ) → (Fin M → ℝ) → ℝ)
    (C : (Fin L → ℝ) → (Fin M → ℝ) → Matrix (Fin L) (Fin L) ℝ)
    (D : (Fin L → ℝ) → (Fin M → ℝ) → Matrix (Fin M) (Fin M) ℝ) (β γ κ V : ℝ) (ν : Fin d → ℝ)
    (i j : Fin L) (lo hi : InterfaceTrace L M d) : Prop where
  velocity_jump : ∑ k, (hi.v k - lo.v k) * ν k = 0
  pressure_jump : hi.p - lo.p = β * γ * κ
  chemPot_jump : tangentProj hi.μ = tangentProj lo.μ
  speciesPot_jump :
    chemSpecies N (Pi.single j 1) hi.σ = chemSpecies N (Pi.single i 1) lo.σ
  gibbsThomson : β * γ * κ =
    (tangentProj hi.μ j - N (Pi.single j 1) hi.σ +
        ∑ m, hi.σ m * chemSpecies N (Pi.single j 1) hi.σ m) -
      (tangentProj lo.μ i - N (Pi.single i 1) lo.σ +
        ∑ m, lo.σ m * chemSpecies N (Pi.single i 1) lo.σ m)
  phase_velocity : ∀ l, (-V + ∑ k, lo.v k * ν k) *
      ((Pi.single j 1 : Fin L → ℝ) l - (Pi.single i 1 : Fin L → ℝ) l) =
    ∑ k, ((∑ l', C (Pi.single j 1) hi.σ l l' * hi.gradProjChemPot l' k) -
      ∑ l', C (Pi.single i 1) lo.σ l l' * lo.gradProjChemPot l' k) * ν k
  species_velocity : ∀ m, (-V + ∑ k, lo.v k * ν k) * (hi.σ m - lo.σ m) =
    ∑ k, ((∑ m', D (Pi.single j 1) hi.σ m m' * hi.gradSpeciesPot m' k) -
      ∑ m', D (Pi.single i 1) lo.σ m m' * lo.gradSpeciesPot m' k) * ν k

/-- **One-sided traces of the two-phase model.** The limits, from one bulk phase, of the
pressure $p$, the velocity $v$, the reduced chemical potential $\tilde\mu$, the nutrient
density $\sigma$ and the gradients $\nabla\tilde\mu$ and $\nabla\sigma$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
structure TwoPhaseTrace (d : ℕ) where
  /-- The pressure trace. -/
  p : ℝ
  /-- The velocity trace. -/
  v : Fin d → ℝ
  /-- The trace of the reduced chemical potential `μ̃ = (μ₂ - μ₁) / 2`. -/
  μ : ℝ
  /-- The nutrient density trace. -/
  σ : ℝ
  /-- The trace of `∇μ̃`. -/
  gradμ : Fin d → ℝ
  /-- The trace of `∇σ`. -/
  gradσ : Fin d → ℝ

/-- **Multiphase traces of two-phase traces.** For $\chi_\sigma \in \mathbb R$, the traces with
the same pressure and velocity, chemical potentials $\mu = (-\tilde\mu, \tilde\mu)$, gradient
$\nabla(\mathbb P\mu) = (-\nabla\tilde\mu, \nabla\tilde\mu)$, nutrient density $(\sigma)$ and
$\nabla N_{,\sigma} = \chi_\sigma \nabla\sigma$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
noncomputable def TwoPhaseTrace.lift (χσ : ℝ) (τ : TwoPhaseTrace d) : InterfaceTrace 2 1 d where
  p := τ.p
  v := τ.v
  μ := ![-τ.μ, τ.μ]
  σ := ![τ.σ]
  gradProjChemPot := ![-τ.gradμ, τ.gradμ]
  gradSpeciesPot := ![χσ • τ.gradσ]

/-- **Two-phase sharp-interface conditions.** At a point of the interface $\Gamma$ between the
host phase (traces $H$) and the tumour phase (traces $T$), with unit normal $\nu$ pointing from
$H$ into $T$, normal velocity $\mathcal V$, mean curvature $\kappa$, constant $\beta$, surface
tension $\gamma$ = `surfaceTension`, reduced mobility $m$, nutrient mobility $n$ and constants
$\chi_\sigma, \chi_\varphi$, where $m$ and $n$ are evaluated at the bulk values $\tilde\varphi = 1$
in $T$ and $\tilde\varphi = -1$ in $H$, and $[f]^T_H = f_T - f_H$:

* $[v]^T_H \cdot \nu = 0$, $[\tilde\mu]^T_H = 0$, $[p]^T_H = \beta \gamma \kappa$ and
  $[\sigma]^T_H = 2 \chi_\varphi / \chi_\sigma$;
* $\beta \gamma \kappa = 2 \tilde\mu_T + \frac{\chi_\sigma}2 [\sigma^2]^T_H$;
* $2 (-\mathcal V + v_H \cdot \nu) = [m(\tilde\varphi) \nabla\tilde\mu]^T_H \cdot \nu$;
* $(-\mathcal V + v_H \cdot \nu) [\sigma]^T_H
  = \chi_\sigma [n(\tilde\varphi)\nabla\sigma]^T_H \cdot \nu$.

With Lean's $x / 0 = 0$, the nutrient jump condition reads $[\sigma]^T_H = 0$ when
$\chi_\sigma = 0$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3, Eq. (3.38). -/
structure IsTwoPhaseSharpInterface (χσ χφ β κ V : ℝ) (m n : ℝ → ℝ) (ν : Fin d → ℝ)
    (H T : TwoPhaseTrace d) : Prop where
  velocity_jump : ∑ k, (T.v k - H.v k) * ν k = 0
  chemPot_jump : T.μ = H.μ
  pressure_jump : T.p - H.p = β * surfaceTension * κ
  nutrient_jump : T.σ - H.σ = 2 * χφ / χσ
  gibbsThomson : β * surfaceTension * κ = 2 * T.μ + χσ / 2 * (T.σ ^ 2 - H.σ ^ 2)
  phase_velocity : 2 * (-V + ∑ k, H.v k * ν k) =
    ∑ k, (m 1 * T.gradμ k - m (-1) * H.gradμ k) * ν k
  nutrient_velocity : (-V + ∑ k, H.v k * ν k) * (T.σ - H.σ) =
    χσ * ∑ k, (n 1 * T.gradσ k - n (-1) * H.gradσ k) * ν k

private theorem tangentProj_neg_self (a : ℝ) : tangentProj ![-a, a] = ![-a, a] := by
  funext i
  fin_cases i <;> simp [tangentProj, Fin.sum_univ_two]

private theorem single_zero_eq : (Pi.single 0 1 : Fin 2 → ℝ) = twoPhaseState (-1) := by
  funext i
  fin_cases i <;> simp [twoPhaseState]

private theorem single_one_eq : (Pi.single 1 1 : Fin 2 → ℝ) = twoPhaseState 1 := by
  funext i
  fin_cases i <;> simp [twoPhaseState]

/-- **The multiphase conditions give the two-phase conditions.** Let $\chi_\sigma \ne 0$, let
$m_1, m_2$ be bare mobilities with $m_1(1) + m_2(0) \ne 0$ and $m_1(0) + m_2(1) \ne 0$, and let
$n$ be a nutrient mobility. If the multiphase sharp-interface conditions (3.36) hold between the
host phase $0$ and the tumour phase $1$ for the chemical energy
$N = \frac{\chi_\sigma}2 \sigma^2 + 2 \chi_\varphi \sigma \varphi_1$, the bare-mobility tensor
(2.43) of $m_1, m_2$, the scalar nutrient mobility $D(\varphi, \sigma) = n(\varphi_2 - \varphi_1)$,
the surface tension $\gamma$ = `surfaceTension`, and the multiphase traces of the two-phase
traces $H$ and $T$ (`TwoPhaseTrace.lift`), then the two-phase conditions (3.38) hold for $H$ and
$T$ with the reduced mobility $m$ of (2.46).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3, Eqs. (3.36) and (3.38). -/
theorem isTwoPhaseSharpInterface_of_isSharpInterfaceJump {χσ χφ β κ V : ℝ}
    {m₁ m₂ n : ℝ → ℝ} {ν : Fin d → ℝ} {H T : TwoPhaseTrace d} (hχ : χσ ≠ 0)
    (hH : m₁ 1 + m₂ 0 ≠ 0) (hT : m₁ 0 + m₂ 1 ≠ 0)
    (h : IsSharpInterfaceJump (twoPhaseChemicalEnergy χσ χφ)
      (fun u _ => bareMobilityTensor ![m₁, m₂] u) (fun u _ => !![n (u 1 - u 0)])
      β surfaceTension κ V ν 0 1 (H.lift χσ) (T.lift χσ)) :
    IsTwoPhaseSharpInterface χσ χφ β κ V (twoPhaseMobility m₁ m₂) n ν H T := by
  obtain ⟨hv, hp, hμ, hN, hgt, hphase, hspec⟩ := h
  have hC0 : bareMobilityTensor ![m₁, m₂] (Pi.single 0 1) =
      (twoPhaseMobility m₁ m₂ (-1) / 4) • !![(1 : ℝ), -1; -1, 1] := by
    rw [single_zero_eq]
    exact bareMobilityTensor_twoPhaseState m₁ m₂ (-1) (by norm_num; exact hH)
  have hC1 : bareMobilityTensor ![m₁, m₂] (Pi.single 1 1) =
      (twoPhaseMobility m₁ m₂ 1 / 4) • !![(1 : ℝ), -1; -1, 1] := by
    rw [single_one_eq]
    exact bareMobilityTensor_twoPhaseState m₁ m₂ 1 (by norm_num; exact hT)
  have hNσ : ∀ (u : Fin 2 → ℝ) (s : Fin 1 → ℝ),
      chemSpecies (twoPhaseChemicalEnergy χσ χφ) u s = ![χσ * s 0 + 2 * χφ * u 0] := by
    intro u s
    funext m
    fin_cases m
    simpa using chemSpecies_twoPhaseChemicalEnergy χσ χφ u s
  simp only [TwoPhaseTrace.lift, tangentProj_neg_self, hNσ] at hv hp hμ hN hgt hphase hspec
  have hμ' : T.μ = H.μ := by simpa using congrFun hμ 1
  refine ⟨hv, hμ', hp, ?_, ?_, ?_, ?_⟩
  · have := congrFun hN 0
    simp at this
    field_simp
    linarith
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, twoPhaseChemicalEnergy, ne_eq, zero_ne_one, not_false_eq_true,
      Pi.single_eq_of_ne, mul_zero, add_zero, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_const, Finset.card_singleton, one_smul, Matrix.cons_val_zero, Pi.single_eq_same,
      mul_one] at hgt
    rw [hgt, hμ']
    ring
  · have := hphase 1
    simp only [Fin.isValue, Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true,
      Pi.single_eq_of_ne, sub_zero, mul_one, hC1, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one, smul_eq_mul, Pi.neg_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, mul_neg, neg_mul, neg_neg, hC0] at this
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · have := hspec 0
    simp only [Fin.isValue, Matrix.cons_val_fin_one, Finset.univ_unique, Fin.default_eq_zero,
      Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, sub_zero,
      Matrix.of_apply, Matrix.cons_val', Pi.smul_apply, smul_eq_mul, Finset.sum_const,
      Finset.card_singleton, one_smul, one_ne_zero, zero_sub] at this
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

end Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
