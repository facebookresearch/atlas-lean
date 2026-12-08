/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
public import Domains.Biology.CancerGenomics.TwoPhaseSharpInterface

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniqueness of the interface profile

A differentiable function whose derivative satisfies $\phi'' = \phi^3 - \phi$, with limits
$\phi(-\infty) = -1$, $\phi(+\infty) = 1$ and $\phi(0) = 0$, equals the interface profile
$\tanh(z / \sqrt 2)$. The proof uses conservation of energy, the mean value theorem,
and integrating factors to determine the initial slope and prove first-order uniqueness.

## Source

H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, *A multiphase Cahn–Hilliard–Darcy model for tumour
growth with necrosis*, Math. Models Methods Appl. Sci. 28 (2018) 525–577, arXiv:1701.06656.
Equation, theorem and section numbers follow arXiv:1701.06656v1.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyEqInterfaceProfile

open MeasureTheory Filter Topology
open Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy

private theorem linear_zero (f a : ℝ → ℝ) (ha : Continuous a)
    (hf : ∀ x, HasDerivAt f (a x * f x) x) (h0 : f 0 = 0) : ∀ x, f x = 0 := by
  let F : ℝ → ℝ := fun x => Real.exp (-(∫ t in (0 : ℝ)..x, a t)) * f x
  have hF : ∀ x, HasDerivAt F 0 x := by
    intro x
    have hI := intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 x)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
    convert (hI.neg.exp.mul (hf x)) using 1
    dsimp [F]
    ring
  have heq := is_const_of_deriv_eq_zero (fun x => (hF x).differentiableAt)
    (fun x => (hF x).deriv)
  intro x
  have h := heq x 0
  dsimp [F] at h
  simp only [h0, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (Real.exp_pos _))

private theorem riccati_unique (f g : ℝ → ℝ) (r : ℝ)
    (hf : ∀ x, HasDerivAt f (r * (1 - f x ^ 2)) x)
    (hg : ∀ x, HasDerivAt g (r * (1 - g x ^ 2)) x) (h0 : f 0 = g 0) : f = g := by
  have h := linear_zero (fun x => f x - g x) (fun x => -r * (f x + g x))
    (continuous_const.mul ((continuous_iff_continuousAt.mpr fun x =>
      (hf x).continuousAt).add (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt)))
    (fun x => by
      convert (hf x).sub (hg x) using 1
      ring) (sub_eq_zero.mpr h0)
  exact funext fun x => sub_eq_zero.mp (h x)

private theorem energy_constant (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (hφ' : ∀ z, HasDerivAt (deriv φ) (φ z ^ 3 - φ z) z) :
    ∀ x, deriv φ x ^ 2 / 2 - twoPhasePotential (φ x) =
      deriv φ 0 ^ 2 / 2 - twoPhasePotential (φ 0) := by
  have hd : ∀ x, HasDerivAt (fun z => deriv φ z ^ 2 / 2 - twoPhasePotential (φ z)) 0 x := by
    intro x
    convert ((hφ' x).pow 2 |>.div_const 2).sub
      ((hasDerivAt_twoPhasePotential (φ x)).comp x (hφ x).hasDerivAt) using 1
    · rfl
    · ring
  exact fun x => is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) x 0

private theorem energy_zero (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (hφ' : ∀ z, HasDerivAt (deriv φ) (φ z ^ 3 - φ z) z)
    (htop : Tendsto φ atTop (𝓝 1)) :
    deriv φ 0 ^ 2 / 2 - twoPhasePotential (φ 0) = 0 := by
  have hex : ∀ x : ℝ, ∃ c ∈ Set.Ioo x (x + 1), deriv φ c = φ (x + 1) - φ x := by
    intro x
    obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope φ (by linarith : x < x + 1)
      hφ.continuous.continuousOn hφ.differentiableOn
    exact ⟨c, hc, by simpa using hd⟩
  choose c hc hd using hex
  have hct : Tendsto c atTop atTop := tendsto_atTop_mono (fun x => (hc x).1.le) tendsto_id
  have hdt : Tendsto (fun x => deriv φ (c x)) atTop (𝓝 0) := by
    have h := (htop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub htop
    simpa only [Function.comp_apply, id_eq, sub_self, ← hd] using h
  have hpt : Tendsto (fun x => twoPhasePotential (φ (c x))) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (htop.comp hct |>.pow 2)).pow 2
      |>.div_const 4
    simpa only [one_pow, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div,
      twoPhasePotential, Function.comp_apply] using h
  have ht : Tendsto (fun x => deriv φ (c x) ^ 2 / 2 - twoPhasePotential (φ (c x)))
      atTop (𝓝 0) := by
    simpa using (hdt.pow 2 |>.div_const 2).sub hpt
  have he := energy_constant φ hφ hφ'
  have hcst : Tendsto (fun _ : ℝ => deriv φ 0 ^ 2 / 2 - twoPhasePotential (φ 0))
      atTop (𝓝 0) := ht.congr fun x => he (c x)
  exact tendsto_const_nhds_iff.mp hcst

private theorem first_order (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (hφ' : ∀ z, HasDerivAt (deriv φ) (φ z ^ 3 - φ z) z)
    (h0 : φ 0 = 0) (hr : 2 * deriv φ 0 ^ 2 = 1) :
    ∀ x, HasDerivAt φ (deriv φ 0 * (1 - φ x ^ 2)) x := by
  let r := deriv φ 0
  have hz : ∀ x, deriv φ x - r * (1 - φ x ^ 2) = 0 := by
    apply linear_zero (fun x => deriv φ x - r * (1 - φ x ^ 2))
      (fun x => 2 * r * φ x) (continuous_const.mul hφ.continuous)
    · intro x
      convert (hφ' x).sub ((((hφ x).hasDerivAt.pow 2).const_sub 1).const_mul r) using 1
      dsimp [r]
      simp only [pow_one]
      linear_combination (φ x ^ 3 - φ x) * hr
    · simp [h0, r]
  intro x
  convert (hφ x).hasDerivAt using 1
  exact (sub_eq_zero.mp (hz x)).symm

/-- **Uniqueness of the interface profile.** Let $\phi : \mathbb R \to \mathbb R$ be
differentiable, with a derivative $\phi'$ that has derivative $\phi'' = \phi^3 - \phi$ at every
point (that is $\phi'' = \tilde\Psi'(\phi)$ for $\tilde\Psi(s) = \frac14 (1 - s^2)^2$), with
$\phi(z) \to -1$ as $z \to -\infty$, $\phi(z) \to 1$ as $z \to \infty$, and $\phi(0) = 0$. Then
$\phi(z) = \tanh(z / \sqrt 2)$ for every $z$ (`interfaceProfile`).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
public theorem eq_interfaceProfile (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (hφ' : ∀ z, HasDerivAt (deriv φ) (φ z ^ 3 - φ z) z)
    (hbot : Tendsto φ atBot (𝓝 (-1))) (htop : Tendsto φ atTop (𝓝 1)) (h0 : φ 0 = 0) :
    φ = interfaceProfile
    := by
  have he := energy_zero φ hφ hφ' htop
  rw [h0, twoPhasePotential] at he
  have hr : 2 * deriv φ 0 ^ 2 = 1 := by nlinarith
  have hs : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsq : deriv φ 0 ^ 2 = (1 / √2 : ℝ) ^ 2 := by nlinarith
  have hf := first_order φ hφ hφ' h0 hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hn
  · apply riccati_unique φ interfaceProfile (1 / √2)
    · intro x
      simpa only [hp] using hf x
    · intro x
      convert hasDerivAt_interfaceProfile x using 1
      ring
    · simpa only [interfaceProfile_zero] using h0
  · have hneg : φ = fun x => -interfaceProfile x := by
      apply riccati_unique φ (fun x => -interfaceProfile x) (-(1 / √2))
      · intro x
        simpa only [hn] using hf x
      · intro x
        convert (hasDerivAt_interfaceProfile x).neg using 1
        ring
      · simpa only [interfaceProfile_zero, neg_zero] using h0
    have hlim : Tendsto φ atBot (𝓝 1) := by
      rw [hneg]
      simpa only [neg_neg] using tendsto_interfaceProfile_atBot.neg
    have h := tendsto_nhds_unique hbot hlim
    norm_num at h

end Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyEqInterfaceProfile
