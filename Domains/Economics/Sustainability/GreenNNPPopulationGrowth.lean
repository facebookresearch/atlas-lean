/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Green NNP per person grows at the interest rate net of population growth

J. C. V. Pezzey (*One-sided sustainability tests with amenities, and changes in technology, trade
and population*, J. Environ. Econ. Manag. 48 (2004), 613–631, §4) extends the one-sided
sustainability tests to a population `N(t) = e^{n t}` growing exponentially, with total utility
`N^z u(c)` for consumption per person `c`. In per-person variables the planner maximizes
`∫ u(c) e^{-(ρ - z n) t} dt`, and along the optimal path the current-value Hamiltonian is

`H̃* = u(c*) + Ψ̃ · k̇* + ψ_t`,

with investment prices `Ψ̃` for the capital stocks per person `k` and a co-state `ψ_t` for time.
Deflating by the two positive factors `λ` and `π` of the source gives the real prices
`P = ∇u(c*) / (λ π)` and `Q = Ψ̃ / (λ π)`, the individual value of time `q_t = ψ_t / (λ π)` and the
real interest rate `R = ρ + (1 - z) n - λ'/λ - π'/π`. Individual green NNP is
`y = P · c* + Q · k̇*`, augmented green NNP is `y† = y + q_t`, and augmented net investment is
`Q · k̇* + q_t`.

The source's equation (45), with (49) as its form in augmented variables, is that augmented green
NNP per person grows at the interest rate net of population growth times augmented net investment
per person,

`d/dt (P · c* + Q · k̇* + q_t) = (R - n) (Q · k̇* + q_t)`,

whenever the Hamiltonian grows as `Ḣ* = (ρ - z n) (Ψ̃ · k̇* + ψ_t)` (Asheim and Weitzman's Lemma 1
for the per-person economy, the source's (44)) and the Divisia condition `Ṗ · c* = 0` holds.

## Main definitions

* `marginalUtility`: the gradient `∇u(x)`, the coordinates of the Fréchet differential of `u` at
  `x` in the standard basis.
* `hamiltonian`: `u(c*) + Ψ̃ · k̇* + ψ_t`.
* `consumptionPrice`, `investmentPrice`, `valueOfTime`: `P`, `Q` and `q_t`.
* `realInterestRate`: `R = ρ + (1 - z) n - λ'/λ - π'/π`.
* `greenNNP`, `augmentedGreenNNP`, `augmentedNetInvestment`: `y`, `y†` and `Q · k̇* + q_t`.

## Main results

* `hasDerivAt_augmentedGreenNNP`: the growth identity at a time `t`.
* `augmentedNetInvestment_eq`: `Q · k̇* + q_t = Q · (i* - n k*) + q_t` when `i* = k̇* + n k*`.

## Implementation notes

Every quantity is a function of time, and the statement is made at a single time `t`, which
gives the statement on any interval at once. The population growth rate `n` is the variable `gN`,
since `n` is the number of capital stocks. The page assumes the two equalities of Asheim and
Weitzman's Lemma 1,
`∇u(c*) · ċ* + d/dt (Ψ̃ · k̇* + ψ_t) = Ḣ* = (ρ - z n)(Ψ̃ · k̇* + ψ_t)`; the first is the chain rule
once `u` is differentiable at `c*(t)`, so it is proved here and only the second is assumed. Of the
deflators only `λ(t) ≠ 0` and `π(t) ≠ 0` are used, where the page has them positive, and the
identity needs none of the source's standing assumptions `n > 0`, `0 ≤ z ≤ 1` and `ρ > 0`: it
holds for all real `ρ`, `z` and `n`.

## References

* J. C. V. Pezzey, *One-sided sustainability tests with amenities, and changes in technology, trade
  and population*, Journal of Environmental Economics and Management 48 (2004), no. 1, 613–631,
  <https://doi.org/10.1016/j.jeem.2003.10.002>, Section 4, equations (40)–(49).
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Economics.Sustainability.GreenNNPPopulationGrowth

open Matrix

variable {m n : ℕ}

/-- **Marginal utility** `∇u(x)`: the coordinates of the Fréchet differential of `u` at `x` in the
standard basis of `ℝ^m`, so that its `i`-th coordinate is `∂u/∂xᵢ (x)`. -/
noncomputable def marginalUtility (u : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i => fderiv ℝ u x (Pi.single i 1)

/-- **The current-value Hamiltonian per person** along a path: `u(c*(s)) + Ψ̃(s) · k̇*(s) + ψ_s`,
for consumption per person `c`, net investment per person `kdot`, investment prices `Ψ` and the
co-state `ψ` of time. -/
def hamiltonian (u : (Fin m → ℝ) → ℝ) (c : ℝ → Fin m → ℝ) (kdot Ψ : ℝ → Fin n → ℝ)
    (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  u (c s) + Ψ s ⬝ᵥ kdot s + ψ s

/-- **Real consumption prices** `P(s) = ∇u(c*(s)) / (λ(s) π(s))`. -/
noncomputable def consumptionPrice (u : (Fin m → ℝ) → ℝ) (c : ℝ → Fin m → ℝ)
    (lam pin : ℝ → ℝ) (s : ℝ) : Fin m → ℝ :=
  (lam s * pin s)⁻¹ • marginalUtility u (c s)

/-- **Real investment prices** `Q(s) = Ψ̃(s) / (λ(s) π(s))`. -/
noncomputable def investmentPrice (Ψ : ℝ → Fin n → ℝ) (lam pin : ℝ → ℝ) (s : ℝ) : Fin n → ℝ :=
  (lam s * pin s)⁻¹ • Ψ s

/-- **The individual value of time** `q(s) = ψ_s / (λ(s) π(s))`. -/
noncomputable def valueOfTime (ψ lam pin : ℝ → ℝ) (s : ℝ) : ℝ :=
  ψ s / (lam s * pin s)

/-- **The real interest rate** `R(s) = ρ + (1 - z) n - λ'(s)/λ(s) - π'(s)/π(s)`, for the utility
discount rate `ρ`, the population exponent `z` of total utility `N^z u(c)` and the population growth
rate `n` (`gN`). -/
noncomputable def realInterestRate (ρ z gN : ℝ) (lam pin : ℝ → ℝ) (s : ℝ) : ℝ :=
  ρ + (1 - z) * gN - deriv lam s / lam s - deriv pin s / pin s

/-- **Individual green NNP** `y(s) = P(s) · c*(s) + Q(s) · k̇*(s)`. -/
noncomputable def greenNNP (u : (Fin m → ℝ) → ℝ) (c : ℝ → Fin m → ℝ) (kdot Ψ : ℝ → Fin n → ℝ)
    (lam pin : ℝ → ℝ) (s : ℝ) : ℝ :=
  consumptionPrice u c lam pin s ⬝ᵥ c s + investmentPrice Ψ lam pin s ⬝ᵥ kdot s

/-- **Augmented net investment per person** `Q(s) · k̇*(s) + q(s)`. -/
noncomputable def augmentedNetInvestment (kdot Ψ : ℝ → Fin n → ℝ) (ψ lam pin : ℝ → ℝ)
    (s : ℝ) : ℝ :=
  investmentPrice Ψ lam pin s ⬝ᵥ kdot s + valueOfTime ψ lam pin s

/-- **Augmented individual green NNP** `y†(s) = y(s) + q(s)
= P(s) · c*(s) + Q(s) · k̇*(s) + q(s)`. -/
noncomputable def augmentedGreenNNP (u : (Fin m → ℝ) → ℝ) (c : ℝ → Fin m → ℝ)
    (kdot Ψ : ℝ → Fin n → ℝ) (ψ lam pin : ℝ → ℝ) (s : ℝ) : ℝ :=
  greenNNP u c kdot Ψ lam pin s + valueOfTime ψ lam pin s

/-- Augmented green NNP is consumption valued at `P` plus augmented net investment. -/
theorem augmentedGreenNNP_eq (u : (Fin m → ℝ) → ℝ) (c : ℝ → Fin m → ℝ)
    (kdot Ψ : ℝ → Fin n → ℝ) (ψ lam pin : ℝ → ℝ) (s : ℝ) :
    augmentedGreenNNP u c kdot Ψ ψ lam pin s =
      consumptionPrice u c lam pin s ⬝ᵥ c s + augmentedNetInvestment kdot Ψ ψ lam pin s := by
  simp only [augmentedGreenNNP, greenNNP, augmentedNetInvestment]
  ring

/-- **Augmented net investment in gross terms.** With gross investment per person
`i* = k̇* + n k*`, augmented net investment is `Q · (i* - n k*) + q_t`. -/
theorem augmentedNetInvestment_eq (kdot Ψ : ℝ → Fin n → ℝ) (ψ lam pin : ℝ → ℝ)
    (k i : ℝ → Fin n → ℝ) (gN s : ℝ) (hi : i s = kdot s + gN • k s) :
    augmentedNetInvestment kdot Ψ ψ lam pin s =
      investmentPrice Ψ lam pin s ⬝ᵥ (i s - gN • k s) + valueOfTime ψ lam pin s := by
  simp [augmentedNetInvestment, hi]

/-- The derivative of a dot product of two differentiable vector-valued functions. -/
private lemma hasDerivAt_dotProduct {ι : Type*} [Fintype ι] {f g : ℝ → ι → ℝ} {f' g' : ι → ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have hf' := hasDerivAt_pi.1 hf
  have hg' := hasDerivAt_pi.1 hg
  have h : HasDerivAt (fun s => ∑ i, f s i * g s i) (∑ i, (f' i * g t i + f t i * g' i)) t :=
    HasDerivAt.fun_sum fun i _ => (hf' i).mul (hg' i)
  have he : ∑ i, (f' i * g t i + f t i * g' i) = f' ⬝ᵥ g t + f t ⬝ᵥ g' := by
    simp [dotProduct, Finset.sum_add_distrib]
  rw [he] at h
  exact h

/-- The Fréchet differential of `u` applied to a vector is the gradient's dot product with it. -/
private lemma fderiv_apply_eq_marginalUtility_dotProduct (u : (Fin m → ℝ) → ℝ)
    (x v : Fin m → ℝ) : fderiv ℝ u x v = marginalUtility u x ⬝ᵥ v := by
  have h := ((fderiv ℝ u x : (Fin m → ℝ) →L[ℝ] ℝ) : (Fin m → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ v
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [h]
  simp only [dotProduct, marginalUtility, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

/-- **Augmented green NNP per person grows at the interest rate net of population growth times
augmented net investment per person** (Pezzey 2004, equations (45) and (49)).

At a time `t`, let consumption per person `c`, net investment per person `kdot`, the
investment prices `Ψ`, the co-state `ψ` of time and the deflators `λ` (`lam`) and `π` (`pin`) be
differentiable, with `λ(t) ≠ 0` and `π(t) ≠ 0`, and let the utility `u` be differentiable at
`c(t)`. Write `n` (`gN`) for the population growth rate. Suppose that

* the Hamiltonian `H̃*(s) = u(c(s)) + Ψ(s) · kdot(s) + ψ(s)` has derivative
  `(ρ - z n) (Ψ(t) · kdot(t) + ψ(t))` at `t`, the second equality of Asheim and Weitzman's Lemma 1
  for the per-person economy (the first, `∇u(c) · ċ + d/dt (Ψ · kdot + ψ) = Ḣ*`, is the chain rule
  and is proved here), and
* the Divisia condition holds: the consumption prices `P(s) = ∇u(c(s)) / (λ(s) π(s))` have a
  derivative `Ṗ(t)` at `t` with `Ṗ(t) · c(t) = 0`.

Then augmented green NNP `y† = P · c + Q · kdot + q` has derivative
`(R(t) - n)(Q(t) · kdot(t) + q(t))` at `t`, where `Q = Ψ/(λ π)`, `q = ψ/(λ π)` and
`R = ρ + (1 - z) n - λ'/λ - π'/π`. This holds for all real `ρ`, `z` and `n`. -/
theorem hasDerivAt_augmentedGreenNNP {u : (Fin m → ℝ) → ℝ} {c : ℝ → Fin m → ℝ}
    {kdot Ψ : ℝ → Fin n → ℝ} {ψ lam pin : ℝ → ℝ} {ρ z gN t : ℝ}
    {cdot : Fin m → ℝ} {kddot Ψdot : Fin n → ℝ} {ψdot lamdot pindot : ℝ} {Pdot : Fin m → ℝ}
    (hc : HasDerivAt c cdot t) (hu : DifferentiableAt ℝ u (c t))
    (hk : HasDerivAt kdot kddot t) (hΨ : HasDerivAt Ψ Ψdot t) (hψ : HasDerivAt ψ ψdot t)
    (hlam : HasDerivAt lam lamdot t) (hpin : HasDerivAt pin pindot t)
    (hlam0 : lam t ≠ 0) (hpin0 : pin t ≠ 0)
    (hL : HasDerivAt (hamiltonian u c kdot Ψ ψ) ((ρ - z * gN) * (Ψ t ⬝ᵥ kdot t + ψ t)) t)
    (hP : HasDerivAt (consumptionPrice u c lam pin) Pdot t) (hD : Pdot ⬝ᵥ c t = 0) :
    HasDerivAt (augmentedGreenNNP u c kdot Ψ ψ lam pin)
      ((realInterestRate ρ z gN lam pin t - gN) * augmentedNetInvestment kdot Ψ ψ lam pin t) t := by
  -- the deflator `D = λ π` and the undeflated augmented net investment `X = Ψ · kdot + ψ`
  set D : ℝ → ℝ := fun s => lam s * pin s with hDdef
  set X : ℝ → ℝ := fun s => Ψ s ⬝ᵥ kdot s + ψ s with hXdef
  have hD0 : D t ≠ 0 := mul_ne_zero hlam0 hpin0
  have hDd : HasDerivAt D (lamdot * pin t + lam t * pindot) t := hlam.mul hpin
  have hXd : HasDerivAt X (Ψdot ⬝ᵥ kdot t + Ψ t ⬝ᵥ kddot + ψdot) t :=
    (hasDerivAt_dotProduct hΨ hk).add hψ
  -- the first equality of Lemma 1, by the chain rule
  have hUc : HasDerivAt (fun s => u (c s)) (fderiv ℝ u (c t) cdot) t :=
    hu.hasFDerivAt.comp_hasDerivAt t hc
  have hH : HasDerivAt (hamiltonian u c kdot Ψ ψ)
      (fderiv ℝ u (c t) cdot + (Ψdot ⬝ᵥ kdot t + Ψ t ⬝ᵥ kddot + ψdot)) t := by
    have := hUc.add hXd
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [hamiltonian, Pi.add_apply, hXdef]
    ring
  have hLemma : fderiv ℝ u (c t) cdot + (Ψdot ⬝ᵥ kdot t + Ψ t ⬝ᵥ kddot + ψdot) =
      (ρ - z * gN) * X t := hH.unique hL
  -- consumption valued at `P`: by the Divisia condition its derivative is `P · ċ`
  have hPc : HasDerivAt (fun s => consumptionPrice u c lam pin s ⬝ᵥ c s)
      ((D t)⁻¹ * fderiv ℝ u (c t) cdot) t := by
    have h := hasDerivAt_dotProduct hP hc
    rw [hD, zero_add] at h
    convert h using 1
    simp only [consumptionPrice, hDdef, smul_dotProduct, smul_eq_mul,
      fderiv_apply_eq_marginalUtility_dotProduct]
  -- augmented net investment is `X / D`
  have hA : HasDerivAt (fun s => X s / D s)
      (((Ψdot ⬝ᵥ kdot t + Ψ t ⬝ᵥ kddot + ψdot) * D t - X t * (lamdot * pin t + lam t * pindot))
        / D t ^ 2) t := hXd.div hDd hD0
  have hAeq : ∀ s, augmentedNetInvestment kdot Ψ ψ lam pin s = X s / D s := by
    intro s
    simp only [augmentedNetInvestment, investmentPrice, valueOfTime, hXdef, hDdef,
      smul_dotProduct, smul_eq_mul]
    rw [add_div, div_eq_inv_mul, div_eq_inv_mul]
  have hsum := hPc.add hA
  have hR : realInterestRate ρ z gN lam pin t =
      ρ + (1 - z) * gN - lamdot / lam t - pindot / pin t := by
    simp [realInterestRate, hlam.deriv, hpin.deriv]
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [augmentedGreenNNP_eq, hAeq, Pi.add_apply]
  · rw [hR, hAeq]
    have hXeq : fderiv ℝ u (c t) cdot = (ρ - z * gN) * X t -
        (Ψdot ⬝ᵥ kdot t + Ψ t ⬝ᵥ kddot + ψdot) := by linear_combination hLemma
    rw [hXeq]
    simp only [hDdef] at hD0 ⊢
    field_simp
    ring

end Domains.Economics.Sustainability.GreenNNPPopulationGrowth
