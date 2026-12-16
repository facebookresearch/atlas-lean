/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MorphogenGradient
public import Mathlib.Order.Monotone.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Positional error and optimal morphogen decay length

`positionalError` defines the linearized shot-noise error of the steady morphogen profile,
and `fixedFluxError` varies its decay length while fixing diffusion and source flux.
For positive readout position, noise prefactor, diffusion coefficient and source flux,
`optimal_decayLength` proves the profile and error formulas for every positive decay length,
strict decrease below the readout position, strict increase above it, and a unique global
minimum there. The proof uses the derivative of the squared error on intervals containing
the minimizing endpoint.

## References

F. Tostevin, P. R. ten Wolde and M. Howard, "Fundamental Limits to Position
Determination by Concentration Gradients", PLoS Computational Biology 3(4) (2007), e78,
Results and Methods, https://doi.org/10.1371/journal.pcbi.0030078;
T. Gregor, D. W. Tank, E. F. Wieschaus and W. Bialek, "Probing the Limits to Positional
Information", Cell 130(1) (2007), 153–164, https://doi.org/10.1016/j.cell.2007.05.025.
-/

@[expose] public section

namespace WantedExt.Biology.MorphogenPositionalErrorWanted

open MathlibExt.Biology.Dynamics.MorphogenGradient

/-- The linearized positional error `√(α c(x)) / |c'(x)|` at readout position `x` of the
steady-state morphogen profile `c = profile D k j` (diffusion coefficient `D`, degradation rate `k`,
source flux `j`), for shot-noise concentration variance `α * c(x)`; `c'(x)` is the derivative of `c`
at `x`, and a zero derivative gives `0` (`t / 0 = 0`). -/
noncomputable def positionalError (D k j α x : ℝ) : ℝ :=
  Real.sqrt (α * profile D k j x) / |deriv (profile D k j) x|

/-- For all real `D`, `k`, `j`, `α` and `x`, the positional error `positionalError D k j α x`
equals `√(α c(x)) / |-c(x) / λ|`, where `c = profile D k j` and `λ = decayLength D k`. -/
theorem positionalError_eq_slope (D k j α x : ℝ) :
    positionalError D k j α x =
      Real.sqrt (α * profile D k j x) / |-profile D k j x / decayLength D k| := by
  rw [positionalError, (hasDerivAt_profile D k j x).deriv]

/-- Positional error as decay length varies with fixed diffusion coefficient and source flux;
`k = D / ℓ²` gives decay length `ℓ` and source amplitude `j₀ * ℓ / D` when `D, ℓ > 0`. -/
noncomputable def fixedFluxError (D j₀ α x ℓ : ℝ) : ℝ :=
  positionalError D (D / ℓ ^ 2) j₀ α x

private theorem fixed_flux_spec (x α D j₀ ℓ : ℝ)
    (hα : 0 < α) (hD : 0 < D) (hj₀ : 0 < j₀) (hℓ : 0 < ℓ) :
    decayLength D (D / ℓ ^ 2) = ℓ ∧
    (∀ y : ℝ, profile D (D / ℓ ^ 2) j₀ y =
      (j₀ * ℓ / D) * Real.exp (-y / ℓ)) ∧
    fixedFluxError D j₀ α x ℓ =
      ℓ * Real.sqrt (α * profile D (D / ℓ ^ 2) j₀ x) / profile D (D / ℓ ^ 2) j₀ x ∧
    fixedFluxError D j₀ α x ℓ =
      Real.sqrt (α * D / j₀) * Real.sqrt ℓ * Real.exp (x / (2 * ℓ)) ∧
    0 ≤ fixedFluxError D j₀ α x ℓ ∧
    fixedFluxError D j₀ α x ℓ ^ 2 = (α * D / j₀) * ℓ * Real.exp (x / ℓ) := by
  have hk : 0 < D / ℓ ^ 2 := div_pos hD (sq_pos_of_pos hℓ)
  have hlength : decayLength D (D / ℓ ^ 2) = ℓ := by
    unfold decayLength
    rw [show D / (D / ℓ ^ 2) = ℓ ^ 2 by field_simp]
    exact Real.sqrt_sq hℓ.le
  have hprofile (y : ℝ) : profile D (D / ℓ ^ 2) j₀ y =
      (j₀ * ℓ / D) * Real.exp (-y / ℓ) := by
    unfold profile
    rw [sqrt_mul_eq hD hk, hlength]
    congr 1
    field_simp
  have hp : 0 < profile D (D / ℓ ^ 2) j₀ x := by
    rw [hprofile]
    exact mul_pos (div_pos (mul_pos hj₀ hℓ) hD) (Real.exp_pos _)
  have herror : fixedFluxError D j₀ α x ℓ =
      ℓ * Real.sqrt (α * profile D (D / ℓ ^ 2) j₀ x) /
        profile D (D / ℓ ^ 2) j₀ x := by
    unfold fixedFluxError positionalError
    rw [(hasDerivAt_profile D (D / ℓ ^ 2) j₀ x).deriv, hlength,
      abs_div, abs_neg, abs_of_pos hp, abs_of_pos hℓ]
    field_simp
  have hnonneg : 0 ≤ fixedFluxError D j₀ α x ℓ := by
    rw [herror]
    exact div_nonneg (mul_nonneg hℓ.le (Real.sqrt_nonneg _)) hp.le
  have hsquare : fixedFluxError D j₀ α x ℓ ^ 2 =
      (α * D / j₀) * ℓ * Real.exp (x / ℓ) := by
    rw [herror, div_pow, mul_pow, Real.sq_sqrt (mul_pos hα hp).le]
    calc
      ℓ ^ 2 * (α * profile D (D / ℓ ^ 2) j₀ x) /
          profile D (D / ℓ ^ 2) j₀ x ^ 2 =
          α * ℓ ^ 2 / profile D (D / ℓ ^ 2) j₀ x := by
        field_simp
      _ = (α * D / j₀) * ℓ * Real.exp (x / ℓ) := by
        rw [hprofile, neg_div, Real.exp_neg]
        field_simp
  have hA : 0 < α * D / j₀ := div_pos (mul_pos hα hD) hj₀
  have hexp : Real.exp (x / (2 * ℓ)) ^ 2 = Real.exp (x / ℓ) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hclosed : (Real.sqrt (α * D / j₀) * Real.sqrt ℓ *
      Real.exp (x / (2 * ℓ))) ^ 2 = (α * D / j₀) * ℓ * Real.exp (x / ℓ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hℓ.le, hexp]
  have hclosed_pos : 0 < Real.sqrt (α * D / j₀) * Real.sqrt ℓ *
      Real.exp (x / (2 * ℓ)) :=
    mul_pos (mul_pos (Real.sqrt_pos.2 hA) (Real.sqrt_pos.2 hℓ)) (Real.exp_pos _)
  refine ⟨hlength, hprofile, herror, ?_, hnonneg, hsquare⟩
  nlinarith

private theorem hasDerivAt_squared_error (x A ℓ : ℝ) (hℓ : 0 < ℓ) :
    HasDerivAt (fun t : ℝ ↦ A * t * Real.exp (x / t))
      (A * Real.exp (x / ℓ) * (ℓ - x) / ℓ) ℓ := by
  have h := ((hasDerivAt_id ℓ).mul
    ((hasDerivAt_const ℓ x).div (hasDerivAt_id ℓ) hℓ.ne').exp).const_mul A
  dsimp at h
  convert h using 1
  · funext t
    ring
  · simp only [one_mul, mul_one, zero_mul, zero_sub]
    field_simp
    ring

/-- **Optimal morphogen decay length under fixed source flux.** Fix positive readout position
`x`, noise prefactor `α`, diffusion coefficient `D`, and source flux `j₀`. For every `ℓ > 0`,
the existing steady profile with degradation rate `D / ℓ²` has decay length `ℓ` and concentration
`c(y) = (j₀ * ℓ / D) * exp (-y / ℓ)`, so `c₀ = j₀ * ℓ / D` and `j₀ = D * c₀ / ℓ`.
With measurement standard deviation `sqrt (α * c(x))`, its linearized positional error
`sqrt (α * c(x)) / |c'(x)| = ℓ * sqrt (α * c(x)) / c(x)` equals
`sqrt (α * D / j₀) * sqrt ℓ * exp (x / (2 * ℓ))`. This error is strictly decreasing on `(0, x)`,
strictly increasing on `(x, ∞)`, and has its unique global minimum over `ℓ > 0` at `ℓ = x`.

Sources: F. Tostevin, P. R. ten Wolde and M. Howard, "Fundamental Limits to Position
Determination by Concentration Gradients", PLoS Computational Biology 3(4) (2007), e78,
Results and Methods, https://doi.org/10.1371/journal.pcbi.0030078;
T. Gregor, D. W. Tank, E. F. Wieschaus and W. Bialek, "Probing the Limits to Positional
Information", Cell 130(1) (2007), 153–164, https://doi.org/10.1016/j.cell.2007.05.025. -/
public theorem optimal_decayLength (x α D j₀ : ℝ)
    (hx : 0 < x) (hα : 0 < α) (hD : 0 < D) (hj₀ : 0 < j₀) :
    (∀ ℓ : ℝ, 0 < ℓ →
      decayLength D (D / ℓ ^ 2) = ℓ ∧
      (∀ y : ℝ, profile D (D / ℓ ^ 2) j₀ y =
        (j₀ * ℓ / D) * Real.exp (-y / ℓ)) ∧
      fixedFluxError D j₀ α x ℓ =
        ℓ * Real.sqrt (α * profile D (D / ℓ ^ 2) j₀ x) / profile D (D / ℓ ^ 2) j₀ x ∧
      fixedFluxError D j₀ α x ℓ =
        Real.sqrt (α * D / j₀) * Real.sqrt ℓ * Real.exp (x / (2 * ℓ))) ∧
    StrictAntiOn (fixedFluxError D j₀ α x) (Set.Ioo 0 x) ∧
    StrictMonoOn (fixedFluxError D j₀ α x) (Set.Ioi x) ∧
    (∀ ℓ : ℝ, 0 < ℓ →
      fixedFluxError D j₀ α x x ≤ fixedFluxError D j₀ α x ℓ ∧
      (fixedFluxError D j₀ α x ℓ = fixedFluxError D j₀ α x x ↔ ℓ = x))
    := by
  have hA : 0 < α * D / j₀ := div_pos (mul_pos hα hD) hj₀
  have hnonneg (ℓ : ℝ) (hℓ : 0 < ℓ) : 0 ≤ fixedFluxError D j₀ α x ℓ :=
    (fixed_flux_spec x α D j₀ ℓ hα hD hj₀ hℓ).2.2.2.2.1
  have hsquare (ℓ : ℝ) (hℓ : 0 < ℓ) :
      fixedFluxError D j₀ α x ℓ ^ 2 = (α * D / j₀) * ℓ * Real.exp (x / ℓ) :=
    (fixed_flux_spec x α D j₀ ℓ hα hD hj₀ hℓ).2.2.2.2.2
  let g : ℝ → ℝ := fun ℓ ↦ (α * D / j₀) * ℓ * Real.exp (x / ℓ)
  have hcont : ContinuousOn g (Set.Ioi 0) := by
    intro ℓ hℓ
    exact (hasDerivAt_squared_error x (α * D / j₀) ℓ hℓ).continuousAt.continuousWithinAt
  have hganti : StrictAntiOn g (Set.Ioc 0 x) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 x)
      (hcont.mono (fun ℓ hℓ ↦ hℓ.1)) ?_
    intro ℓ hℓ
    rw [interior_Ioc] at hℓ
    rw [(hasDerivAt_squared_error x (α * D / j₀) ℓ hℓ.1).deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hA (Real.exp_pos _)) (sub_neg.mpr hℓ.2)) hℓ.1
  have hgmono : StrictMonoOn g (Set.Ici x) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x)
      (hcont.mono (fun ℓ hℓ ↦ lt_of_lt_of_le hx hℓ)) ?_
    intro ℓ hℓ
    rw [interior_Ici] at hℓ
    have hℓpos : 0 < ℓ := hx.trans hℓ
    rw [(hasDerivAt_squared_error x (α * D / j₀) ℓ hℓpos).deriv]
    exact div_pos (mul_pos (mul_pos hA (Real.exp_pos _)) (sub_pos.mpr hℓ)) hℓpos
  have hanti : StrictAntiOn (fixedFluxError D j₀ α x) (Set.Ioc 0 x) := by
    intro a ha b hb hab
    apply (sq_lt_sq₀ (hnonneg b hb.1) (hnonneg a ha.1)).mp
    rw [hsquare b hb.1, hsquare a ha.1]
    exact hganti ha hb hab
  have hmono : StrictMonoOn (fixedFluxError D j₀ α x) (Set.Ici x) := by
    intro a ha b hb hab
    apply (sq_lt_sq₀ (hnonneg a (lt_of_lt_of_le hx ha))
      (hnonneg b (lt_of_lt_of_le hx hb))).mp
    rw [hsquare a (lt_of_lt_of_le hx ha), hsquare b (lt_of_lt_of_le hx hb)]
    exact hgmono ha hb hab
  refine ⟨?_, hanti.mono (fun ℓ hℓ ↦ ⟨hℓ.1, hℓ.2.le⟩),
    hmono.mono (fun ℓ hℓ ↦ hℓ.le), ?_⟩
  · intro ℓ hℓ
    have h := fixed_flux_spec x α D j₀ ℓ hα hD hj₀ hℓ
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro ℓ hℓ
    rcases lt_trichotomy ℓ x with hlt | rfl | hgt
    · have hstrict := hanti ⟨hℓ, hlt.le⟩ ⟨hx, le_rfl⟩ hlt
      exact ⟨hstrict.le, ⟨fun he ↦ (hstrict.ne he.symm).elim,
        fun he ↦ (hlt.ne he).elim⟩⟩
    · exact ⟨le_rfl, iff_of_true rfl rfl⟩
    · have hstrict := hmono le_rfl hgt.le hgt
      exact ⟨hstrict.le, ⟨fun he ↦ (hstrict.ne he.symm).elim,
        fun he ↦ (hgt.ne he.symm).elim⟩⟩

end WantedExt.Biology.MorphogenPositionalErrorWanted
