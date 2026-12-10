/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The second-order divided difference of a holomorphic function

If `ψ` is holomorphic on an open set `Ω ∋ c`, then
`k(s) = (ψ(s) - ψ(c) - ψ'(c)(s - c)) / (s - c)²` for `s ≠ c`, with `k(c) = ψ''(c)/2`, is holomorphic
on `Ω`. In Mathlib's terms `k = dslope (dslope ψ c) c`.

The module also has the divided differences of every order, `(swap dslope a)^[n] f`:
`Complex.differentiableOn_iterate_dslope` (they are differentiable on `Ω` when `f` is) and
`Complex.iterate_dslope_self` (at the base point, the `k`-th one of an analytic function is its
`k`-th Taylor coefficient). They come from `Complex.differentiableOn_dslope` by induction and from
the power series of `f` at `a` (`HasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope`).

`Complex.differentiableOn_iterate_dslope` and `Complex.iterate_dslope_self` moved here from
`MathlibExt/Analysis/Complex/TaylorRemainder.lean`. They revise
`iterate_dslope_differentiableOn` and `iterate_dslope_eq_iteratedDeriv_div_factorial` of v1
ComplexVariables target 11
(`v1/Atlas/ComplexVariables/code/TaylorComplex.lean` at commit
`6191bf1ba03d204784385ef5be2472be88035b93`). The archived formalization and its original
license/provenance remain in `v1/` (the original license text is `LICENSE-v1`).

## Proof

`dslope (dslope ψ c) c` is `(swap dslope c)^[2] ψ`, so its holomorphy is
`Complex.differentiableOn_iterate_dslope` at `n = 2` and its value at `c` is
`Complex.iterate_dslope_self` at `k = 2`; the value off `c` unfolds the two slopes.
-/

@[expose] public section

open Function

namespace Complex

open scoped Nat Topology

/-- **The divided differences of a holomorphic function are holomorphic.** Let `f : ℂ → ℂ` and
`a ∈ ℂ`, and let `f₀ = f` and `fₙ₊₁ = dslope fₙ a`, so that `fₙ₊₁(z) = (fₙ(z) - fₙ(a))/(z - a)` for
`z ≠ a`, `fₙ₊₁(a) = fₙ'(a)`, and `fₙ = (swap dslope a)^[n] f`. If `f` is holomorphic on a
neighbourhood `Ω` of `a`, every `fₙ` is holomorphic on `Ω`. -/
theorem differentiableOn_iterate_dslope {f : ℂ → ℂ} {Ω : Set ℂ} {a : ℂ}
    (hΩ : Ω ∈ 𝓝 a) (hf : DifferentiableOn ℂ f Ω) (n : ℕ) :
    DifferentiableOn ℂ ((swap dslope a)^[n] f) Ω := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (differentiableOn_dslope hΩ).2 ih

/-- **The divided differences at the base point are the Taylor coefficients.** Let `f : ℂ → ℂ` and
`a ∈ ℂ`, and let `f₀ = f` and `fₙ₊₁ = dslope fₙ a`, so that `fₙ₊₁(z) = (fₙ(z) - fₙ(a))/(z - a)` for
`z ≠ a`, `fₙ₊₁(a) = fₙ'(a)`, and `fₙ = (swap dslope a)^[n] f`. If `f` is analytic at `a`, then
`fₖ(a) = f⁽ᵏ⁾(a)/k!`, the `k`-th Taylor coefficient of `f` at `a`, for every `k`. -/
theorem iterate_dslope_self {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (k : ℕ) :
    (swap dslope a)^[k] f a = iteratedDeriv k f a / k ! := by
  obtain ⟨p, hp⟩ := hf
  have hcoeff : (swap dslope a)^[k] f a = p.coeff k :=
    calc (swap dslope a)^[k] f a = (FormalMultilinearSeries.fslope^[k] p).coeff 0 :=
          ((hp.has_fpower_series_iterate_dslope_fslope k).coeff_zero 1).symm
      _ = p.coeff k := by rw [FormalMultilinearSeries.coeff_iterate_fslope, zero_add]
  obtain ⟨r, hpr⟩ := hp
  have hfac := hpr.factorial_smul 1 k
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    nsmul_eq_mul] at hfac
  rw [hcoeff, ← hfac]
  exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 k.factorial_ne_zero)).symm

end Complex

namespace MetaMathlibExt

open Filter Set Topology

/-- **The second-order divided difference of a holomorphic function is holomorphic.** Let `ψ` be
holomorphic on an open set `Ω` of `ℂ` containing `c`, and put
$$k(s) = \frac{\psi(s) - \psi(c) - \psi'(c)(s - c)}{(s - c)^2} \quad (s \ne c), \qquad
  k(c) = \frac{\psi''(c)}{2}.$$
Then `k` is holomorphic on `Ω`.

Here `k` is `dslope (dslope ψ c) c`; the conjuncts are its holomorphy on `Ω`, its value at `s ≠ c`,
and its value `deriv (deriv ψ) c / 2` at `c`.

Source: Mathlib, `Complex.differentiableOn_dslope` in
`Mathlib/Analysis/Complex/RemovableSingularity.lean`, applied twice; used for the residue
evaluation in J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.2. -/
theorem differentiableOn_dslope_dslope {Ω : Set ℂ} (hΩ : IsOpen Ω) {c : ℂ} (hc : c ∈ Ω)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ Ω) :
    DifferentiableOn ℂ (dslope (dslope ψ c) c) Ω ∧
      (∀ s, s ≠ c →
        dslope (dslope ψ c) c s = (ψ s - ψ c - deriv ψ c * (s - c)) / (s - c) ^ 2) ∧
      dslope (dslope ψ c) c c = deriv (deriv ψ) c / 2 := by
  refine ⟨Complex.differentiableOn_iterate_dslope (hΩ.mem_nhds hc) hψ 2, fun s hs => ?_, ?_⟩
  · have hsc : s - c ≠ 0 := sub_ne_zero.2 hs
    rw [dslope_of_ne _ hs, slope_def_field, dslope_of_ne _ hs, slope_def_field, dslope_same]
    field_simp
  · have h := Complex.iterate_dslope_self (hψ.analyticAt (hΩ.mem_nhds hc)) 2
    simpa [iteratedDeriv_succ, iteratedDeriv_one, Nat.factorial_two] using h

end MetaMathlibExt
