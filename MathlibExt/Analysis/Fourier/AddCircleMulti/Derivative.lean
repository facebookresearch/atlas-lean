/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/Analysis/Fourier/AddCircleMulti.lean` (Mathlib), the three local instances normalising the
measure on `UnitAddCircle` (its `MeasureSpace`, Haar measure and probability measure instances):
Copyright (c) 2023 David Loeffler. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: David Loeffler
-/

module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Fourier coefficients of derivatives on the torus

For `Ψ : (Fin D → ℝ) → ℂ`, `MathlibExt.Analysis.Fourier.AddCircleMulti.periodize Ψ` is the function
on the torus `UnitAddTorus (Fin D)` obtained by reading each coordinate through its representative
in `(0, 1]`. This file computes the Fourier coefficients of the derivatives of `Ψ` and assembles
them into a Sobolev energy identity.

The hypotheses differ between the results. The coefficient integral `mFourierCoeff_periodize`
holds for every `Ψ`, and Parseval for each iterated derivative,
`hasSum_sq_mFourierCoeff_periodize`, only needs `Ψ` smooth. The derivative rules and the energy
identity also assume that `Ψ` is supported in the open unit cube. Their proofs integrate by parts
on the cube, and the boundary terms cannot be dropped for an arbitrary smooth function: for the
nonperiodic function `Ψ x = x` on `ℝ` the derivative rule fails at `m = 0`. The support hypothesis
makes these boundary terms vanish. For a smooth `ℤᵈ`-periodic function they cancel instead, but
that case is not treated here.

The coordinate rule is `ĉ(∂Ψ/∂xⱼ)(m) = 2 π i mⱼ ĉ(Ψ)(m)`, proved by integration by parts on each
one-dimensional slice of the cube; iterating it gives the factor `∏ₜ 2 π i m (v t)` for an
iterated derivative in the directions `v`. Combining this with Mathlib's Parseval identity
`UnitAddTorus.hasSum_sq_mFourierCoeff`, applied to each derivative, yields

`∑ₘ (∑_{k ≤ s} ((2π)² |m|²)ᵏ) |ĉ(Ψ)(m)|² = ∑_{k ≤ s} ∑ᵥ ‖∂ᵛΨ‖²_{L²(cube)}`,

the left-hand weight being comparable to the usual `(1 + 4π²|m|²)ˢ`: it lies between
`2⁻ˢ (1 + 4π²|m|²)ˢ` and `(1 + 4π²|m|²)ˢ` (`sobolevWeight_le_one_add_pow`,
`one_add_pow_le_sobolevWeight`), and differs from it in general for `s ≥ 2` (at `m = 0` both
are `1`). The sum over `v` runs over ordered tuples of directions, so a mixed derivative of
multi-index `α` and order `k` is counted `k!/α!` times.

A separate section bounds the weighted tail on the lattice. Let `ρ, N > 0` and let the
order-`(s+1)` weighted terms be summable. Summing the order-`s` weighted terms over the
frequencies with `latticeEnergy m > N` then gives at most `(ρ N)⁻¹` times the full order-`(s+1)`
sum, so the high frequencies contribute arbitrarily little as `N` grows — the input to
Rellich-type compactness arguments.

## Main definitions

* `MathlibExt.Analysis.Fourier.AddCircleMulti.latticeEnergy`: the frequency energy `∑ⱼ mⱼ²`.
* `MathlibExt.Analysis.Fourier.AddCircleMulti.sobolevWeight`: the weight `∑_{k ≤ s} (ρ E m)ᵏ`.
* `MathlibExt.Analysis.Fourier.AddCircleMulti.periodize`: the function induced on the torus.
* `MathlibExt.Analysis.Fourier.AddCircleMulti.iteratedDirDeriv`: the iterated derivative in
  coordinate directions.

## Main results

* `MathlibExt.Analysis.Fourier.AddCircleMulti.mFourierCoeff_periodize_fderiv` and
  `mFourierCoeff_periodize_iteratedDirDeriv`: the Fourier coefficients of a coordinate derivative
  and of an iterated derivative.
* `MathlibExt.Analysis.Fourier.AddCircleMulti.hasSum_sq_mFourierCoeff_periodize`: Parseval for each
  iterated derivative.
* `MathlibExt.Analysis.Fourier.AddCircleMulti.hasSum_weight_periodize`: the weighted Sobolev energy
  identity, summed over ordered direction tuples.
* `MathlibExt.Analysis.Fourier.AddCircleMulti.sobolevWeight_le_one_add_pow` and
  `one_add_pow_le_sobolevWeight`: for `ρ ≥ 0`, the weight is comparable to `(1 + ρ E m)ˢ`.
* `MathlibExt.Analysis.Fourier.AddCircleMulti.sobolevWeight_tsum_tail_le` and
  `sobolevWeight_tsum_subtype_tail_le`: the weighted tail bound on the lattice.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open MeasureTheory Complex Filter
open scoped ContDiff
open scoped Topology

namespace MathlibExt.Analysis.Fourier.AddCircleMulti

section WeightedTail

variable {d : Type*} [Fintype d]

/-- The energy `∑ⱼ (mⱼ)²` of a lattice point `m : d → ℤ`, the squared Euclidean norm of the
frequency. -/
def latticeEnergy (m : d → ℤ) : ℝ :=
  ∑ j, (m j : ℝ) ^ 2

/-- The Sobolev weight `∑_{k ≤ s} (ρ E m)ᵏ` of order `s` at a frequency `m`, where
`E m = latticeEnergy m`, for any real `ρ`. For `ρ ≥ 0` it is comparable to the usual Sobolev
weight `(1 + ρ E m)ˢ`, lying between `2⁻ˢ (1 + ρ E m)ˢ` and `(1 + ρ E m)ˢ`
(`sobolevWeight_le_one_add_pow`, `one_add_pow_le_sobolevWeight`), and differs from it in general
for `s ≥ 2` (at `m = 0` both are `1`). For `ρ = (2π)²` and `Ψ` smooth and supported in the open
unit cube, `hasSum_weight_periodize` identifies the weighted sum of the squared moduli of the
Fourier coefficients of `periodize Ψ` with a sum of `L²` energies of derivatives of `Ψ`. -/
def sobolevWeight (ρ : ℝ) (s : ℕ) (m : d → ℤ) : ℝ :=
  ∑ k ∈ Finset.range (s + 1), (ρ * latticeEnergy m) ^ k

/-- The frequency energy is nonnegative, being a sum of squares. -/
theorem latticeEnergy_nonneg (m : d → ℤ) : 0 ≤ latticeEnergy m := by
  apply Finset.sum_nonneg
  intro j _
  positivity

/-- For `ρ ≥ 0` the Sobolev weight is nonnegative. -/
theorem sobolevWeight_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℕ) (m : d → ℤ) :
    0 ≤ sobolevWeight ρ s m := by
  apply Finset.sum_nonneg
  intro k _
  exact pow_nonneg (mul_nonneg hρ (latticeEnergy_nonneg m)) k

/-- The weight of order `s + 1` is the weight of order `s` plus `(ρ E m)^(s+1)`. -/
theorem sobolevWeight_succ (ρ : ℝ) (s : ℕ) (m : d → ℤ) :
    sobolevWeight ρ (s + 1) m = sobolevWeight ρ s m + (ρ * latticeEnergy m) ^ (s + 1) := by
  unfold sobolevWeight
  rw [Finset.sum_range_succ]

/-- The weights of consecutive orders satisfy the recurrence
`sobolevWeight ρ (s + 1) m = 1 + ρ E m * sobolevWeight ρ s m`. -/
theorem sobolevWeight_succ_eq_one_add (ρ : ℝ) (s : ℕ) (m : d → ℤ) :
    sobolevWeight ρ (s + 1) m = 1 + (ρ * latticeEnergy m) * sobolevWeight ρ s m := by
  induction s with
  | zero =>
      simp [sobolevWeight, Finset.sum_range_succ]
  | succ s ih =>
      have h1 : sobolevWeight ρ (s + 1 + 1) m
          = sobolevWeight ρ (s + 1) m + (ρ * latticeEnergy m) ^ (s + 1 + 1) :=
        sobolevWeight_succ ρ (s + 1) m
      have h2 : sobolevWeight ρ (s + 1) m
          = sobolevWeight ρ s m + (ρ * latticeEnergy m) ^ (s + 1) :=
        sobolevWeight_succ ρ s m
      have hpow : (ρ * latticeEnergy m) ^ (s + 1 + 1)
          = (ρ * latticeEnergy m) * (ρ * latticeEnergy m) ^ (s + 1) := by
        rw [pow_succ']
      calc sobolevWeight ρ (s + 1 + 1) m
          = sobolevWeight ρ (s + 1) m + (ρ * latticeEnergy m) ^ (s + 1 + 1) := h1
        _ = (1 + (ρ * latticeEnergy m) * sobolevWeight ρ s m)
              + (ρ * latticeEnergy m) ^ (s + 1 + 1) := by rw [ih]
        _ = 1 + (ρ * latticeEnergy m) * sobolevWeight ρ (s + 1) m := by
              rw [h2, hpow]
              ring

/-- For `ρ ≥ 0` the weights increase with the order. -/
theorem sobolevWeight_le_sobolevWeight_succ {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℕ) (m : d → ℤ) :
    sobolevWeight ρ s m ≤ sobolevWeight ρ (s + 1) m := by
  rw [sobolevWeight_succ]
  exact le_add_of_nonneg_right
    (pow_nonneg (mul_nonneg hρ (latticeEnergy_nonneg m)) (s + 1))

/-- `ρ E m` times the weight of order `s` is at most the weight of order `s + 1`. -/
theorem mul_sobolevWeight_le_sobolevWeight_succ {ρ : ℝ} (s : ℕ)
    (m : d → ℤ) :
    (ρ * latticeEnergy m) * sobolevWeight ρ s m ≤ sobolevWeight ρ (s + 1) m := by
  rw [sobolevWeight_succ_eq_one_add]
  exact le_add_of_nonneg_left zero_le_one

/-- If `0 < t ≤ ρ E m`, the weight of order `s` is at most `t⁻¹` times the weight of order
`s + 1`. -/
theorem sobolevWeight_le_inv_mul_sobolevWeight_succ {ρ : ℝ} (hρ : 0 ≤ ρ) {s : ℕ}
    {m : d → ℤ} {t : ℝ} (ht : 0 < t) (htle : t ≤ ρ * latticeEnergy m) :
    sobolevWeight ρ s m ≤ t⁻¹ * sobolevWeight ρ (s + 1) m := by
  have hw : 0 ≤ sobolevWeight ρ s m := sobolevWeight_nonneg hρ s m
  have h1 : t * sobolevWeight ρ s m ≤ sobolevWeight ρ (s + 1) m :=
    le_trans (mul_le_mul_of_nonneg_right htle hw)
      (mul_sobolevWeight_le_sobolevWeight_succ s m)
  have heq : sobolevWeight ρ s m = t⁻¹ * (t * sobolevWeight ρ s m) := by
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt ht), one_mul]
  rw [heq]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht.le)

/-- For `ρ ≥ 0`, the Sobolev weight is at most the usual weight `(1 + ρ E m)ˢ`. -/
theorem sobolevWeight_le_one_add_pow {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℕ) (m : d → ℤ) :
    sobolevWeight ρ s m ≤ (1 + ρ * latticeEnergy m) ^ s := by
  have hx : 0 ≤ ρ * latticeEnergy m := mul_nonneg hρ (latticeEnergy_nonneg m)
  set x := ρ * latticeEnergy m with hxdef
  have hexp : (1 + x) ^ s = ∑ k ∈ Finset.range (s + 1), x ^ k * (s.choose k : ℝ) := by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun k _ => by simp
  rw [sobolevWeight, hexp]
  refine Finset.sum_le_sum fun k hk => ?_
  have h1 : (1 : ℝ) ≤ (s.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  nlinarith [pow_nonneg hx k]

/-- For `ρ ≥ 0`, the usual weight `(1 + ρ E m)ˢ` is at most `2ˢ` times the Sobolev weight, so
the two are comparable up to a constant depending only on `s`. -/
theorem one_add_pow_le_sobolevWeight {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℕ) (m : d → ℤ) :
    (1 + ρ * latticeEnergy m) ^ s ≤ 2 ^ s * sobolevWeight ρ s m := by
  have hx : 0 ≤ ρ * latticeEnergy m := mul_nonneg hρ (latticeEnergy_nonneg m)
  set x := ρ * latticeEnergy m with hxdef
  have hexp : (1 + x) ^ s = ∑ k ∈ Finset.range (s + 1), x ^ k * (s.choose k : ℝ) := by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun k _ => by simp
  rw [sobolevWeight, hexp, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h2 : (s.choose k : ℝ) ≤ 2 ^ s := by exact_mod_cast Nat.choose_le_two_pow s k
  nlinarith [pow_nonneg hx k]

/-- For `ρ ≥ 0`, summability at order `s + 1` implies summability at order `s`, since the
weights are then nonnegative and increase with the order. -/
theorem sobolevWeight_summable_of_succ {c : (d → ℤ) → ℂ} {ρ : ℝ} {s : ℕ}
    (hρ : 0 ≤ ρ)
    (hsumm : Summable fun m => sobolevWeight ρ (s + 1) m * ‖c m‖ ^ 2) :
    Summable fun m => sobolevWeight ρ s m * ‖c m‖ ^ 2 := by
  apply Summable.of_nonneg_of_le (f := fun m => sobolevWeight ρ (s + 1) m * ‖c m‖ ^ 2)
    (g := fun m => sobolevWeight ρ s m * ‖c m‖ ^ 2)
  · intro m
    exact mul_nonneg (sobolevWeight_nonneg hρ s m) (by positivity)
  · intro m
    exact mul_le_mul_of_nonneg_right (sobolevWeight_le_sobolevWeight_succ hρ s m)
      (by positivity)
  · exact hsumm

/-- For `ρ ≥ 0`, the order-`s` weighted terms, cut down to the frequencies of energy above `N` and
set to zero elsewhere, form a summable family whenever the order-`(s+1)` terms do. -/
theorem sobolevWeight_summable_tail_of_succ {c : (d → ℤ) → ℂ} {ρ N : ℝ} {s : ℕ}
    (hρ : 0 ≤ ρ)
    (hsumm : Summable fun m => sobolevWeight ρ (s + 1) m * ‖c m‖ ^ 2) :
    Summable fun m =>
      if N < latticeEnergy m then sobolevWeight ρ s m * ‖c m‖ ^ 2 else 0 := by
  have hs : Summable fun m => sobolevWeight ρ s m * ‖c m‖ ^ 2 :=
    sobolevWeight_summable_of_succ hρ hsumm
  apply Summable.of_nonneg_of_le (f := fun m => sobolevWeight ρ s m * ‖c m‖ ^ 2)
    (g := fun m => if N < latticeEnergy m then sobolevWeight ρ s m * ‖c m‖ ^ 2 else 0)
  · intro m
    by_cases h : N < latticeEnergy m
    · simp only [h, ↓reduceIte]
      exact mul_nonneg (sobolevWeight_nonneg hρ s m) (by positivity)
    · simp only [h, ↓reduceIte]
      exact le_rfl
  · intro m
    by_cases h : N < latticeEnergy m
    · simp only [h, ↓reduceIte]
      exact le_rfl
    · simp only [h, ↓reduceIte]
      exact mul_nonneg (sobolevWeight_nonneg hρ s m) (by positivity)
  · exact hs

/-- **Weighted tail bound.** Let `ρ, N > 0` and let the order-`(s+1)` weighted terms be summable.
Summing the order-`s` weighted terms over the frequencies with `latticeEnergy m > N` gives at most
`(ρ N)⁻¹` times the full order-`(s+1)` sum, so the high frequencies contribute arbitrarily little
as `N` grows. -/
theorem sobolevWeight_tsum_tail_le {c : (d → ℤ) → ℂ} {ρ N : ℝ} {s : ℕ}
    (hρ : 0 < ρ) (hN : 0 < N)
    (hsumm : Summable fun m => sobolevWeight ρ (s + 1) m * ‖c m‖ ^ 2) :
    (∑' m, if N < latticeEnergy m then sobolevWeight ρ s m * ‖c m‖ ^ 2 else 0)
      ≤ (ρ * N)⁻¹ * ∑' m, sobolevWeight ρ (s + 1) m * ‖c m‖ ^ 2 := by
  have hpt : ∀ m : d → ℤ,
      (if N < latticeEnergy m then sobolevWeight ρ s m * ‖c m‖ ^ 2 else 0)
        ≤ (ρ * N)⁻¹ * (sobolevWeight ρ (s + 1) m * ‖c m‖ ^ 2) := by
    intro m
    by_cases h : N < latticeEnergy m
    · simp only [h, ↓reduceIte]
      have hw : sobolevWeight ρ s m ≤ (ρ * N)⁻¹ * sobolevWeight ρ (s + 1) m := by
        apply sobolevWeight_le_inv_mul_sobolevWeight_succ hρ.le (t := ρ * N)
          (mul_pos hρ hN)
        exact mul_le_mul_of_nonneg_left h.le hρ.le
      calc sobolevWeight ρ s m * ‖c m‖ ^ 2
          ≤ ((ρ * N)⁻¹ * sobolevWeight ρ (s + 1) m) * ‖c m‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hw (by positivity)
        _ = (ρ * N)⁻¹ * (sobolevWeight ρ (s + 1) m * ‖c m‖ ^ 2) := by ring
    · simp only [h, ↓reduceIte]
      exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hρ.le hN.le))
        (mul_nonneg (sobolevWeight_nonneg hρ.le (s + 1) m) (by positivity))
  have htail : Summable fun m =>
      if N < latticeEnergy m then sobolevWeight ρ s m * ‖c m‖ ^ 2 else 0 :=
    sobolevWeight_summable_tail_of_succ hρ.le hsumm
  have hscaled : Summable fun m =>
      (ρ * N)⁻¹ * (sobolevWeight ρ (s + 1) m * ‖c m‖ ^ 2) :=
    hsumm.mul_left _
  calc (∑' m, if N < latticeEnergy m then sobolevWeight ρ s m * ‖c m‖ ^ 2 else 0)
      ≤ ∑' m, (ρ * N)⁻¹ * (sobolevWeight ρ (s + 1) m * ‖c m‖ ^ 2) :=
        Summable.tsum_le_tsum hpt htail hscaled
    _ = (ρ * N)⁻¹ * ∑' m, sobolevWeight ρ (s + 1) m * ‖c m‖ ^ 2 :=
        tsum_mul_left

/-- The same bound with the sum taken over the subtype `{m | N < latticeEnergy m}` rather than
over all frequencies with the other terms zeroed out. -/
theorem sobolevWeight_tsum_subtype_tail_le {c : (d → ℤ) → ℂ} {ρ N : ℝ} {s : ℕ}
    (hρ : 0 < ρ) (hN : 0 < N)
    (hsumm : Summable fun m => sobolevWeight ρ (s + 1) m * ‖c m‖ ^ 2) :
    (∑' m : ↥{m | N < latticeEnergy m}, sobolevWeight ρ s m.1 * ‖c m.1‖ ^ 2)
      ≤ (ρ * N)⁻¹ * ∑' m, sobolevWeight ρ (s + 1) m * ‖c m‖ ^ 2 := by
  have heq : (∑' m : ↥{m | N < latticeEnergy m},
        sobolevWeight ρ s m.1 * ‖c m.1‖ ^ 2)
      = ∑' m, if N < latticeEnergy m then sobolevWeight ρ s m * ‖c m‖ ^ 2 else 0 := by
    refine Eq.trans (tsum_subtype {m | N < latticeEnergy m}
      (fun m => sobolevWeight ρ s m * ‖c m‖ ^ 2)) ?_
    apply tsum_congr
    intro m
    by_cases h : N < latticeEnergy m
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  rw [heq]
  exact sobolevWeight_tsum_tail_le hρ hN hsumm

end WeightedTail

section Torus

variable {D : ℕ}

/-- The function on the torus `UnitAddTorus (Fin D)` induced by `Ψ : (Fin D → ℝ) → ℂ`, by reading
each coordinate through the representative in `Ioc 0 1`. For `Ψ` supported in the open unit cube
this is the periodisation of `Ψ`. -/
noncomputable def periodize (Ψ : (Fin D → ℝ) → ℂ) : UnitAddTorus (Fin D) → ℂ :=
  fun z => Ψ (fun j => (AddCircle.equivIoc 1 0 (z j)).1)

/-- The iterated derivative of `Ψ` in the coordinate directions `v 0, …, v (k-1)`: the iterated
Fréchet derivative applied to the tuple of standard basis vectors `Pi.single (v t) 1`. -/
noncomputable def iteratedDirDeriv (k : ℕ) (Ψ : (Fin D → ℝ) → ℂ) (v : Fin k → Fin D)
    (x : Fin D → ℝ) : ℂ :=
  iteratedFDeriv ℝ k Ψ x (fun t => Pi.single (v t) 1)

private theorem periodize_coe (Ψ : (Fin D → ℝ) → ℂ) (x : Fin D → ℝ)
    (hx : ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1) :
    periodize Ψ (fun j => (x j : AddCircle (1 : ℝ))) = Ψ x := by
  unfold periodize
  congr 1
  funext j
  rw [AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) (by simpa using hx j)]

private theorem mFourier_neg_coe (m : Fin D → ℤ) (x : Fin D → ℝ) :
    UnitAddTorus.mFourier (-m) (fun j => (x j : AddCircle (1 : ℝ)))
      = ∏ j, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (x j : ℂ)) := by
  change (∏ i, fourier ((-m) i) ((fun j => (x j : AddCircle (1 : ℝ))) i))
      = ∏ j, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (x j : ℂ))
  apply Finset.prod_congr rfl
  intro j _
  simp only [Pi.neg_apply, fourier_apply, fourier_coe_apply']
  congr 1
  push_cast
  ring_nf

/-- The Fourier coefficient of `periodize Ψ` is the integral of `mFourier (-m) • Ψ` over the unit
cube. -/
theorem mFourierCoeff_periodize (Ψ : (Fin D → ℝ) → ℂ) (m : Fin D → ℤ) :
    UnitAddTorus.mFourierCoeff (periodize Ψ) m
      = ∫ x in {x : Fin D → ℝ | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1},
          UnitAddTorus.mFourier (-m) (fun j => (x j : AddCircle (1 : ℝ))) • Ψ x := by
  have h := UnitAddTorus.mFourierCoeff_eq_integral (periodize Ψ) m (fun _ => (0 : ℝ))
  rw [h]
  have hset : {x : Fin D → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)}
      = {x : Fin D → ℝ | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1} := by
    simp
  rw [hset]
  apply setIntegral_congr_fun
  · exact MeasurableSet.univ_pi' (fun i => measurableSet_Ioc)
  · intro x hx
    change ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1 at hx
    change UnitAddTorus.mFourier (-m) (fun i => (x i : AddCircle (1 : ℝ)))
        • periodize Ψ (fun i => (x i : AddCircle (1 : ℝ)))
      = UnitAddTorus.mFourier (-m) (fun j => (x j : AddCircle (1 : ℝ))) • Ψ x
    rw [periodize_coe Ψ x (fun j => by have := hx j; simpa using this)]

private theorem mFourierCoeff_periodize_exp (Ψ : (Fin D → ℝ) → ℂ) (m : Fin D → ℤ) :
    UnitAddTorus.mFourierCoeff (periodize Ψ) m
      = ∫ x in {x : Fin D → ℝ | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1},
          (∏ j, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (x j : ℂ))) * Ψ x := by
  rw [mFourierCoeff_periodize]
  apply setIntegral_congr_fun
  · exact MeasurableSet.univ_pi' (fun i => measurableSet_Ioc)
  · intro x hx
    change UnitAddTorus.mFourier (-m) (fun j => (x j : AddCircle (1 : ℝ))) • Ψ x = _
    rw [mFourier_neg_coe, smul_eq_mul]

private theorem eq_zero_of_not_mem_cube {Ψ : (Fin D → ℝ) → ℂ}
    (hsupp : Function.support Ψ ⊆ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1))
    {x : Fin D → ℝ} (hx : ∃ j, x j ∉ Set.Ioo (0 : ℝ) 1) : Ψ x = 0 := by
  obtain ⟨j, hj⟩ := hx
  by_contra hne
  have hxsupp : x ∈ Function.support Ψ := Function.mem_support.mpr hne
  exact hj (hsupp hxsupp j (Set.mem_univ j))

private theorem tsupport_subset_closedCube {Ψ : (Fin D → ℝ) → ℂ}
    (hsupp : Function.support Ψ ⊆ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1)) :
    tsupport Ψ ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) :=
  closure_minimal
    (fun _x hx j _ => Set.Ioo_subset_Icc_self (hsupp hx j (Set.mem_univ j)))
    (isCompact_univ_pi (fun _ => isCompact_Icc)).isClosed

private theorem hasCompactSupport_of_cube {Ψ : (Fin D → ℝ) → ℂ}
    (hsupp : Function.support Ψ ⊆ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1)) :
    HasCompactSupport Ψ :=
  (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset isClosed_closure
    (tsupport_subset_closedCube hsupp)

private theorem iteratedDirDeriv_succ {Ψ : (Fin D → ℝ) → ℂ}
    (hΨ : ContDiff ℝ ∞ Ψ) (k : ℕ) (w : Fin (k + 1) → Fin D)
    (x : Fin D → ℝ) :
    iteratedDirDeriv (k + 1) Ψ w x
      = fderiv ℝ (fun y => iteratedDirDeriv k Ψ (Fin.tail w) y) x (Pi.single (w 0) 1) := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k Ψ) x :=
    ((hΨ.iteratedFDeriv_right (m := 1) (i := k) (by simp)).differentiable
      (by simp)).differentiableAt
  unfold iteratedDirDeriv
  exact DifferentiableAt.iteratedFDeriv_succ_apply_left' hdiff

private theorem contDiff_iteratedDirDeriv {Ψ : (Fin D → ℝ) → ℂ}
    (hΨ : ContDiff ℝ ∞ Ψ) (k : ℕ) (v : Fin k → Fin D) :
    ContDiff ℝ ∞ (fun x => iteratedDirDeriv k Ψ v x) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin D → ℝ) ℂ
    (fun t => Pi.single (v t) 1)).contDiff.comp
    (hΨ.iteratedFDeriv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (i := k) (by simp))

private theorem support_iteratedDirDeriv_subset {Ψ : (Fin D → ℝ) → ℂ} (k : ℕ) (v : Fin k → Fin D) :
    Function.support (fun x => iteratedDirDeriv k Ψ v x) ⊆ tsupport Ψ := by
  intro x hx
  have hne : iteratedFDeriv ℝ k Ψ x ≠ 0 := by
    intro hzero
    apply hx
    simp [iteratedDirDeriv, hzero]
  exact support_iteratedFDeriv_subset k (Function.mem_support.mpr hne)

private theorem hasCompactSupport_iteratedDirDeriv {Ψ : (Fin D → ℝ) → ℂ}
    (hsupp : Function.support Ψ ⊆ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1))
    (k : ℕ) (v : Fin k → Fin D) :
    HasCompactSupport (fun x => iteratedDirDeriv k Ψ v x) :=
  HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_of_cube hsupp).isCompact
    (support_iteratedDirDeriv_subset k v)

private theorem iteratedDirDeriv_eq_zero_of_not_mem_cube {Ψ : (Fin D → ℝ) → ℂ}
    (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : Function.support Ψ ⊆ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1))
    (k : ℕ) (v : Fin k → Fin D) {x : Fin D → ℝ}
    (hx : ∃ j, x j ∉ Set.Ioo (0 : ℝ) 1) :
    iteratedDirDeriv k Ψ v x = 0 := by
  obtain ⟨j, hj⟩ := hx
  have hfcont : Continuous (fun y => iteratedDirDeriv k Ψ v y) :=
    (contDiff_iteratedDirDeriv hΨ k v).continuous
  have hclosed : IsClosed {y : Fin D → ℝ | iteratedDirDeriv k Ψ v y = 0} :=
    isClosed_eq hfcont continuous_const
  have htsupp : ∀ y ∈ tsupport Ψ, y j ∈ Set.Icc (0 : ℝ) 1 :=
    fun y hy => tsupport_subset_closedCube hsupp hy j (Set.mem_univ j)
  have hzero_lt : ∀ y : Fin D → ℝ, y j < 0 → iteratedDirDeriv k Ψ v y = 0 := by
    intro y hy
    by_contra hne
    have hyts : y ∈ tsupport Ψ :=
      support_iteratedDirDeriv_subset k v (Function.mem_support.mpr hne)
    exact absurd (htsupp y hyts).1 (by linarith)
  have hzero_gt : ∀ y : Fin D → ℝ, (1 : ℝ) < y j → iteratedDirDeriv k Ψ v y = 0 := by
    intro y hy
    by_contra hne
    have hyts : y ∈ tsupport Ψ :=
      support_iteratedDirDeriv_subset k v (Function.mem_support.mpr hne)
    exact absurd (htsupp y hyts).2 (by linarith)
  have hupd : Continuous (fun t : ℝ => Function.update x j t) := by
    rw [continuous_pi_iff]
    intro i
    by_cases h : i = j
    · subst h
      exact continuous_id.congr (fun t => (Function.update_self i t x).symm)
    · exact continuous_const.congr (fun t => (Function.update_of_ne h t x).symm)
  simp only [Set.mem_Ioo, not_and_or] at hj
  rcases hj with hj | hj
  · have hxle : x j ≤ 0 := le_of_not_gt hj
    have hmem : x ∈ closure {y : Fin D → ℝ | y j < 0} := by
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun n => Function.update x j (x j - (1 : ℝ)/(n+1)), fun n => ?_, ?_⟩
      · change (Function.update x j (x j - (1 : ℝ)/(n+1))) j < 0
        rw [Function.update_self]
        have hpos : (0 : ℝ) < (1 : ℝ)/(n+1) := by positivity
        linarith
      · have hval : Filter.Tendsto (fun n : ℕ => x j - (1 : ℝ)/(n+1)) Filter.atTop (𝓝 (x j)) := by
          have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ)/(n+1)) Filter.atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using Filter.Tendsto.const_sub (x j) h0
        have hlim2 : Filter.Tendsto (fun n : ℕ => Function.update x j (x j - (1 : ℝ)/((n:ℝ)+1)))
            Filter.atTop (𝓝 x) := by
          have h := (hupd.tendsto (x j)).comp hval
          rw [Function.update_eq_self] at h
          exact h
        exact hlim2
    have hcl : closure {y : Fin D → ℝ | y j < 0} ⊆ {y : Fin D → ℝ | iteratedDirDeriv k Ψ v y = 0} :=
      closure_minimal (fun y hy => hzero_lt y hy) hclosed
    exact hcl hmem
  · have hxge : (1 : ℝ) ≤ x j := le_of_not_gt hj
    have hmem : x ∈ closure {y : Fin D → ℝ | (1 : ℝ) < y j} := by
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun n => Function.update x j (x j + (1 : ℝ)/(n+1)), fun n => ?_, ?_⟩
      · change (1 : ℝ) < (Function.update x j (x j + (1 : ℝ)/(n+1))) j
        rw [Function.update_self]
        have hpos : (0 : ℝ) < (1 : ℝ)/(n+1) := by positivity
        linarith
      · have hval : Filter.Tendsto (fun n : ℕ => x j + (1 : ℝ)/(n+1)) Filter.atTop (𝓝 (x j)) := by
          have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ)/(n+1)) Filter.atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using Filter.Tendsto.const_add (x j) h0
        have hlim2 : Filter.Tendsto (fun n : ℕ => Function.update x j (x j + (1 : ℝ)/((n:ℝ)+1)))
            Filter.atTop (𝓝 x) := by
          have h := (hupd.tendsto (x j)).comp hval
          rw [Function.update_eq_self] at h
          exact h
        exact hlim2
    have hcl : closure {y : Fin D → ℝ | (1 : ℝ) < y j}
        ⊆ {y : Fin D → ℝ | iteratedDirDeriv k Ψ v y = 0} :=
      closure_minimal (fun y hy => hzero_gt y hy) hclosed
    exact hcl hmem

private theorem support_iteratedDirDeriv_subset_cube {Ψ : (Fin D → ℝ) → ℂ}
    (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : Function.support Ψ ⊆ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1))
    (k : ℕ) (v : Fin k → Fin D) :
    Function.support (fun x => iteratedDirDeriv k Ψ v x)
      ⊆ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1) := by
  intro x hx
  by_contra hnot
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hnot
  exact hx (iteratedDirDeriv_eq_zero_of_not_mem_cube hΨ hsupp k v hnot)

private def insertCoord {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.insertNth j t y

private theorem insertCoord_apply_same {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    insertCoord j t y j = t :=
  Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => ℝ) j t y

private theorem insertCoord_apply_succAbove {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ)
    (i : Fin n) : insertCoord j t y (j.succAbove i) = y i :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => ℝ) j t y i

private theorem fourier_coe_exp {T : ℝ} (n : ℤ) (t : ℝ) :
    (fourier n) (t : AddCircle T)
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ) / (T : ℂ)) := by
  simp only [fourier_apply, fourier_coe_apply']

private theorem fourier_neg_coe (n : ℤ) (t : ℝ) :
    (fourier (-n)) (t : AddCircle (1 : ℝ))
      = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)) := by
  rw [fourier_coe_exp]
  congr 1
  push_cast
  ring_nf

private theorem insertCoord_eq_const_add_smul_single {n : ℕ} (j : Fin (n + 1)) (t : ℝ)
    (y : Fin n → ℝ) :
    insertCoord j t y = insertCoord j 0 y + t • (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) := by
  funext s
  rcases Fin.eq_self_or_eq_succAbove j s with rfl | ⟨i, rfl⟩
  · simp [insertCoord_apply_same, Pi.single_eq_same]
  · simp [insertCoord_apply_succAbove]

private theorem insertCoord_self {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    insertCoord j (x j) (fun i => x (j.succAbove i)) = x := by
  funext s
  rcases Fin.eq_self_or_eq_succAbove j s with rfl | ⟨i, rfl⟩
  · simp [insertCoord_apply_same]
  · simp [insertCoord_apply_succAbove]

private theorem hasDerivAt_slice {n : ℕ} {Ψ : (Fin (n + 1) → ℝ) → ℂ}
    (hΨ : ContDiff ℝ ∞ Ψ) (j : Fin (n + 1))
    (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun t => Ψ (insertCoord j t y))
      (fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ))) t := by
  have hpt : HasDerivAt (fun t => insertCoord j t y)
      (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) t := by
    have heq : (fun t => insertCoord j t y)
        = fun t => insertCoord j 0 y + t • (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) :=
      funext fun t => insertCoord_eq_const_add_smul_single j t y
    rw [heq]
    have h := ((hasDerivAt_id t).smul_const
      (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ)).const_add (insertCoord j 0 y)
    simpa using h
  have hf : HasFDerivAt Ψ (fderiv ℝ Ψ (insertCoord j t y)) (insertCoord j t y) :=
    ((hΨ.differentiable (by simp)).differentiableAt).hasFDerivAt
  exact hf.comp_hasDerivAt t hpt

private theorem exp_prod_insertCoord {n : ℕ} (m : Fin (n + 1) → ℤ) (j : Fin (n + 1)) (t : ℝ)
    (y : Fin n → ℝ) :
    (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
        * ((insertCoord j t y i : ℝ) : ℂ)))
      = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (t : ℂ))
        * ∏ i : Fin n, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I
            * (m (j.succAbove i) : ℂ) * (y i : ℂ)) := by
  have h1 : (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
        * ((insertCoord j t y i : ℝ) : ℂ)))
      = (∏ i, (fun i => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
          * ((insertCoord j t y i : ℝ) : ℂ))) i) := rfl
  rw [h1, Fin.prod_univ_succAbove _ j, insertCoord_apply_same]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [insertCoord_apply_succAbove]

private theorem fderiv_single_eq_iteratedDirDeriv_one {Ψ : (Fin D → ℝ) → ℂ} (j : Fin D)
    (x : Fin D → ℝ) :
    fderiv ℝ Ψ x (Pi.single j (1 : ℝ) : Fin D → ℝ) = iteratedDirDeriv 1 Ψ (fun _ => j) x := by
  unfold iteratedDirDeriv
  exact (iteratedFDeriv_one_apply (fun _ : Fin 1 => (Pi.single j (1 : ℝ) : Fin D → ℝ))).symm

private theorem integral_eq_integral_insertCoord {n : ℕ} (F : (Fin (n + 1) → ℝ) → ℂ)
    (hF : Integrable F) (j : Fin (n + 1)) :
    ∫ x, F x = ∫ y, ∫ t : ℝ, F (insertCoord j t y) := by
  have hpres := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  have hemb := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).measurableEmbedding
  have hGint : Integrable (fun p : ℝ × (Fin n → ℝ) => F (insertCoord j p.1 p.2))
      (volume.prod volume) := by
    have hcomp : Integrable ((fun p : ℝ × (Fin n → ℝ) => F (insertCoord j p.1 p.2))
        ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j)) volume :=
      hF.congr (Filter.Eventually.of_forall fun x => by
        change F x = F (insertCoord j (x j) (fun i => x (j.succAbove i)))
        rw [insertCoord_self])
    exact (hpres.integrable_comp_emb hemb).mp hcomp
  have h1 : (∫ p : ℝ × (Fin n → ℝ), F (insertCoord j p.1 p.2)
        ∂(volume.prod volume)) = ∫ x, F x := by
    have h := hpres.integral_comp' (fun p : ℝ × (Fin n → ℝ) => F (insertCoord j p.1 p.2))
    have hcongr : ∫ x : Fin (n + 1) → ℝ, (fun p : ℝ × (Fin n → ℝ) => F (insertCoord j p.1 p.2))
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j) x) = ∫ x, F x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by
        change F (insertCoord j (x j) (fun i => x (j.succAbove i))) = F x
        rw [insertCoord_self])
    rw [hcongr] at h
    exact h.symm
  rw [← h1, integral_prod _ hGint]
  exact integral_integral_swap hGint

private theorem mFourierCoeff_eq_integral_whole {Φ : (Fin D → ℝ) → ℂ} (m : Fin D → ℤ)
    (hΦ0 : ∀ x, (∃ j, x j ∉ Set.Ioo (0 : ℝ) 1) → Φ x = 0) :
    UnitAddTorus.mFourierCoeff (periodize Φ) m
      = ∫ x, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
          * (x i : ℂ))) * Φ x := by
  rw [mFourierCoeff_periodize_exp]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := (volume : Measure (Fin D → ℝ)))
    (s := {x : Fin D → ℝ | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1})
    (f := fun x => (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
      * (x i : ℂ))) * Φ x) (fun x hx => by
    have hx' : ∃ j, x j ∉ Set.Ioc (0 : ℝ) 1 := by
      by_contra hcon
      rw [not_exists] at hcon
      exact hx (fun j => not_not.mp (hcon j))
    obtain ⟨j, hj⟩ := hx'
    have hjIoo : x j ∉ Set.Ioo (0 : ℝ) 1 := fun h => hj (Set.Ioo_subset_Ioc_self h)
    rw [hΦ0 x ⟨j, hjIoo⟩, mul_zero]))

private theorem inner_ibp {n : ℕ} {Ψ : (Fin (n + 1) → ℝ) → ℂ}
    (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : Function.support Ψ ⊆ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1))
    (j : Fin (n + 1)) (m : Fin (n + 1) → ℤ) (y : Fin n → ℝ) :
    ∫ t : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (t : ℂ))
        * fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ))
      = (2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ))
        * ∫ t : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (t : ℂ))
            * Ψ (insertCoord j t y) := by
  have hderiv : ∀ t, HasDerivAt (fun t => Ψ (insertCoord j t y))
      (fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ))) t :=
    fun t => hasDerivAt_slice hΨ j y t
  have hptcont : Continuous (fun t => insertCoord j t y) := by
    have heq : (fun t => insertCoord j t y)
        = fun t => insertCoord j 0 y + t • (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) :=
      funext fun t => insertCoord_eq_const_add_smul_single j t y
    rw [heq]
    fun_prop
  have hΨ'cont : Continuous (fun x => fderiv ℝ Ψ x (Pi.single j (1 : ℝ))) :=
    ((hΨ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have hφ'cont : Continuous (fun t => fderiv ℝ Ψ (insertCoord j t y)
      (Pi.single j (1 : ℝ))) := hΨ'cont.comp hptcont
  have hφ'int : IntervalIntegrable
      (fun t => fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ))) volume 0 1 :=
    hφ'cont.intervalIntegrable 0 1
  have hφ0 : ∀ t, t ∉ Set.Ioo (0 : ℝ) 1 → Ψ (insertCoord j t y) = 0 := by
    intro t ht
    apply eq_zero_of_not_mem_cube hsupp
    refine ⟨j, ?_⟩
    rw [insertCoord_apply_same]
    exact ht
  have hφ'0 : ∀ t, t < 0 ∨ (1 : ℝ) < t → fderiv ℝ Ψ (insertCoord j t y)
      (Pi.single j (1 : ℝ)) = 0 := by
    intro t ht
    rw [fderiv_single_eq_iteratedDirDeriv_one]
    apply iteratedDirDeriv_eq_zero_of_not_mem_cube hΨ hsupp 1 (fun _ => j)
    refine ⟨j, ?_⟩
    rw [insertCoord_apply_same]
    simp only [Set.mem_Ioo, not_and_or]
    rcases ht with ht | ht
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hpt : ∀ (g : ℝ → ℂ) (t : ℝ),
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (t : ℂ)) * g t
        = (fourier (-(m j))) ((t : ℝ) : AddCircle ((1 : ℝ) - 0)) • g t := by
    intro g t
    rw [fourier_coe_exp, smul_eq_mul]
    congr 1
    congr 1
    push_cast
    ring
  have hL : ∫ t : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (t : ℂ))
        * fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ))
      = fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
          (fun t => fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ))) (m j) := by
    have hfc := fourierCoeffOn_eq_integral
      (fun t => fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ))) (m j)
      (by norm_num : (0 : ℝ) < 1)
    simp only [sub_zero, div_one, one_smul] at hfc
    rw [hfc]
    have h1 : ∫ t : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (t : ℂ))
          * fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ))
        = ∫ t in Set.Ioc (0 : ℝ) 1, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I
            * (m j : ℂ) * (t : ℂ))
            * fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ)) := by
      rw [← integral_Icc_eq_integral_Ioc]
      exact (setIntegral_eq_integral_of_ae_compl_eq_zero
        (Filter.Eventually.of_forall fun t ht => by
          have ht' : t < 0 ∨ (1 : ℝ) < t := by
            simp only [Set.mem_Icc, not_and_or] at ht
            rcases ht with ht | ht
            · exact Or.inl (lt_of_not_ge ht)
            · exact Or.inr (lt_of_not_ge ht)
          rw [hφ'0 t ht', mul_zero])).symm
    rw [h1, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    apply intervalIntegral.integral_congr
    intro t _
    exact hpt (fun t => fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ))) t
  have hR : ∫ t : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (t : ℂ))
          * Ψ (insertCoord j t y)
      = fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
          (fun t => Ψ (insertCoord j t y)) (m j) := by
    have hfc := fourierCoeffOn_eq_integral (fun t => Ψ (insertCoord j t y)) (m j)
      (by norm_num : (0 : ℝ) < 1)
    simp only [sub_zero, div_one, one_smul] at hfc
    rw [hfc]
    have h1 : ∫ t : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (t : ℂ))
          * Ψ (insertCoord j t y)
        = ∫ t in Set.Ioc (0 : ℝ) 1, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I
            * (m j : ℂ) * (t : ℂ)) * Ψ (insertCoord j t y) := by
      rw [← integral_Icc_eq_integral_Ioc]
      exact (setIntegral_eq_integral_of_ae_compl_eq_zero
        (Filter.Eventually.of_forall fun t ht => by
          have ht' : t ∉ Set.Ioo (0 : ℝ) 1 := by
            intro hmem
            exact ht (Set.Ioo_subset_Icc_self hmem)
          rw [hφ0 t ht', mul_zero])).symm
    rw [h1, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    apply intervalIntegral.integral_congr
    intro t _
    exact hpt (fun t => Ψ (insertCoord j t y)) t
  rw [hL, hR]
  by_cases hm : m j = 0
  · have hzero : fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
          (fun t => fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ))) (m j) = 0 := by
      have hfc := fourierCoeffOn_eq_integral
        (fun t => fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ))) 0
        (by norm_num : (0 : ℝ) < 1)
      simp only [sub_zero, div_one, one_smul, neg_zero] at hfc
      rw [hm, hfc]
      simp only [fourier_zero, one_smul]
      have hIntDeriv : IntervalIntegrable
          (deriv (fun t => Ψ (insertCoord j t y))) volume 0 1 := by
        rw [show deriv (fun t => Ψ (insertCoord j t y))
            = (fun t => fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ)))
          from funext fun x => (hderiv x).deriv]
        exact hφ'int
      have hderEq : ∫ x in (0 : ℝ)..1,
            fderiv ℝ Ψ (insertCoord j x y) (Pi.single j (1 : ℝ))
          = ∫ x in (0 : ℝ)..1, deriv (fun t => Ψ (insertCoord j t y)) x :=
        intervalIntegral.integral_congr (fun x _ => ((hderiv x).deriv).symm)
      rw [hderEq, intervalIntegral.integral_deriv_eq_sub
        (fun x _ => (hderiv x).differentiableAt) hIntDeriv]
      rw [hφ0 1 (by simp), hφ0 0 (by simp), sub_self]
    rw [hzero]
    simp [hm]
  · have hIBP := fourierCoeffOn_of_hasDerivAt (by norm_num : (0 : ℝ) < 1) hm
      (fun x _ => hderiv x) hφ'int
    have hφ1 : Ψ (insertCoord j 1 y) = 0 := hφ0 1 (by simp)
    have hφ0' : Ψ (insertCoord j 0 y) = 0 := hφ0 0 (by simp)
    have hfour0 : (fourier (-(m j))) ((0 : ℝ) : AddCircle ((1 : ℝ) - 0)) = 1 := by
      have hcoe : ((0 : ℝ) : AddCircle ((1 : ℝ) - 0)) = 0 := by
        rw [sub_zero]; simp
      rw [hcoe, fourier_eval_zero]
    simp only [hφ1, hφ0', sub_zero, hfour0, one_mul, mul_zero, sub_self,
      Complex.ofReal_one, Complex.ofReal_zero] at hIBP
    have hc : (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ)) ≠ 0 := by
      have h1 : (-2 : ℂ) ≠ 0 := by norm_num
      have h2 : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h3 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have h4 : ((m j : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
    have h2 : (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ))
          * fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
              (fun t => Ψ (insertCoord j t y)) (m j)
        = - fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
            (fun t => fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ))) (m j) := by
      rw [hIBP]
      rw [← mul_assoc, mul_one_div_cancel hc, one_mul, zero_sub]
    have h3 : fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
          (fun t => fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ))) (m j)
        = - ((-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ))
            * fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
                (fun t => Ψ (insertCoord j t y)) (m j)) := by
      have h := congrArg Neg.neg h2
      simp only [neg_neg] at h
      exact h.symm
    rw [h3]
    ring

/-- **Fourier coefficient of a coordinate derivative.** For `Ψ` smooth and supported in the open
unit cube, the `m`-th Fourier coefficient of the periodisation of `∂Ψ/∂xⱼ` is `2 π i mⱼ` times
that of the periodisation of `Ψ`. -/
theorem mFourierCoeff_periodize_fderiv {Ψ : (Fin D → ℝ) → ℂ}
    (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : Function.support Ψ ⊆ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1))
    (j : Fin D) (m : Fin D → ℤ) :
    UnitAddTorus.mFourierCoeff (periodize (fun x => fderiv ℝ Ψ x (Pi.single j 1))) m
      = (2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ))
        * UnitAddTorus.mFourierCoeff (periodize Ψ) m := by
  have hD : 0 < D := Fin.pos_iff_nonempty.mpr ⟨j⟩
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  have hΨ'cont : Continuous (fun x => fderiv ℝ Ψ x (Pi.single j (1 : ℝ))) :=
    ((hΨ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have hEcont : Continuous (fun x : Fin (n + 1) → ℝ =>
      ∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ) * (x i : ℂ))) := by
    fun_prop
  have hΨ'0 : ∀ x, (∃ j', x j' ∉ Set.Ioo (0 : ℝ) 1)
      → fderiv ℝ Ψ x (Pi.single j 1) = 0 := by
    intro x hx
    rw [fderiv_single_eq_iteratedDirDeriv_one]
    exact iteratedDirDeriv_eq_zero_of_not_mem_cube hΨ hsupp 1 (fun _ => j) hx
  have hcoeffΨ : UnitAddTorus.mFourierCoeff (periodize Ψ) m
      = ∫ x, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
          * (x i : ℂ))) * Ψ x :=
    mFourierCoeff_eq_integral_whole m (fun x hx => eq_zero_of_not_mem_cube hsupp hx)
  have hcoeffΨ' : UnitAddTorus.mFourierCoeff
        (periodize (fun x => fderiv ℝ Ψ x (Pi.single j 1))) m
      = ∫ x, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
          * (x i : ℂ))) * fderiv ℝ Ψ x (Pi.single j 1) :=
    mFourierCoeff_eq_integral_whole m hΨ'0
  have hIntΨ : Integrable (fun x => (∏ i, Complex.exp (-2 * (Real.pi : ℂ)
        * Complex.I * (m i : ℂ) * (x i : ℂ))) * Ψ x) :=
    (hEcont.mul hΨ.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_cube hsupp).mul_left
  have hIntΨ' : Integrable (fun x => (∏ i, Complex.exp (-2 * (Real.pi : ℂ)
        * Complex.I * (m i : ℂ) * (x i : ℂ))) * fderiv ℝ Ψ x (Pi.single j 1)) :=
    (hEcont.mul hΨ'cont).integrable_of_hasCompactSupport
      ((HasCompactSupport.fderiv_apply ℝ (hasCompactSupport_of_cube hsupp)
        (Pi.single j 1)).mul_left)
  have hFibΨ : ∫ x, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
        * (x i : ℂ))) * Ψ x
      = ∫ y, ∫ t : ℝ, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
          * ((insertCoord j t y i : ℝ) : ℂ))) * Ψ (insertCoord j t y) :=
    integral_eq_integral_insertCoord _ hIntΨ j
  have hFibΨ' : ∫ x, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
        * (x i : ℂ))) * fderiv ℝ Ψ x (Pi.single j 1)
      = ∫ y, ∫ t : ℝ, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
          * ((insertCoord j t y i : ℝ) : ℂ)))
            * fderiv ℝ Ψ (insertCoord j t y) (Pi.single j 1) :=
    integral_eq_integral_insertCoord _ hIntΨ' j
  have hinner : ∀ y : Fin n → ℝ,
      ∫ t : ℝ, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
          * ((insertCoord j t y i : ℝ) : ℂ)))
            * fderiv ℝ Ψ (insertCoord j t y) (Pi.single j 1)
        = (2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ))
          * ∫ t : ℝ, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
              * ((insertCoord j t y i : ℝ) : ℂ))) * Ψ (insertCoord j t y) := by
    intro y
    have hsplit : ∀ t, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
          * ((insertCoord j t y i : ℝ) : ℂ)))
        = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (t : ℂ))
          * ∏ i : Fin n, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I
              * (m (j.succAbove i) : ℂ) * (y i : ℂ)) :=
      fun t => exp_prod_insertCoord m j t y
    have hA : ∫ t : ℝ, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
          * ((insertCoord j t y i : ℝ) : ℂ))) * Ψ (insertCoord j t y)
        = (∏ i : Fin n, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I
              * (m (j.succAbove i) : ℂ) * (y i : ℂ)))
            * ∫ t : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (t : ℂ))
                * Ψ (insertCoord j t y) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
              * ((insertCoord j t y i : ℝ) : ℂ))) * Ψ (insertCoord j t y)
          = (∏ i : Fin n, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I
                * (m (j.succAbove i) : ℂ) * (y i : ℂ)))
              * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (t : ℂ))
                  * Ψ (insertCoord j t y))
      rw [hsplit t]
      ring
    have hB : ∫ t : ℝ, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
          * ((insertCoord j t y i : ℝ) : ℂ)))
            * fderiv ℝ Ψ (insertCoord j t y) (Pi.single j 1)
        = (∏ i : Fin n, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I
              * (m (j.succAbove i) : ℂ) * (y i : ℂ)))
            * ∫ t : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (t : ℂ))
                * fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
              * ((insertCoord j t y i : ℝ) : ℂ)))
            * fderiv ℝ Ψ (insertCoord j t y) (Pi.single j 1)
          = (∏ i : Fin n, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I
                * (m (j.succAbove i) : ℂ) * (y i : ℂ)))
              * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) * (t : ℂ))
                  * fderiv ℝ Ψ (insertCoord j t y) (Pi.single j (1 : ℝ)))
      rw [hsplit t]
      ring
    rw [hB, hA, inner_ibp hΨ hsupp j m y]
    ring
  calc UnitAddTorus.mFourierCoeff (periodize (fun x => fderiv ℝ Ψ x (Pi.single j 1))) m
      = ∫ y, ∫ t : ℝ, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
          * ((insertCoord j t y i : ℝ) : ℂ)))
            * fderiv ℝ Ψ (insertCoord j t y) (Pi.single j 1) := by
        rw [hcoeffΨ', hFibΨ']
    _ = ∫ y, (2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ))
          * ∫ t : ℝ, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
              * ((insertCoord j t y i : ℝ) : ℂ))) * Ψ (insertCoord j t y) :=
        integral_congr_ae (Filter.Eventually.of_forall hinner)
    _ = (2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ))
          * ∫ y, ∫ t : ℝ, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
              * ((insertCoord j t y i : ℝ) : ℂ))) * Ψ (insertCoord j t y) :=
        integral_const_mul _ _
    _ = (2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ))
          * ∫ x, (∏ i, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)
              * (x i : ℂ))) * Ψ x := by rw [← hFibΨ]
    _ = (2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ))
          * UnitAddTorus.mFourierCoeff (periodize Ψ) m := by rw [hcoeffΨ]

/-- **Fourier coefficient of an iterated derivative.** For `Ψ` smooth and supported in the open unit
cube and directions `v : Fin k → Fin D`, the `m`-th Fourier coefficient of the periodisation of
`iteratedDirDeriv k Ψ v` is `∏ₜ (2 π i m (v t))` times that of the periodisation of `Ψ`. -/
theorem mFourierCoeff_periodize_iteratedDirDeriv {Ψ : (Fin D → ℝ) → ℂ}
    (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : Function.support Ψ ⊆ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1))
    (k : ℕ) (v : Fin k → Fin D) (m : Fin D → ℤ) :
    UnitAddTorus.mFourierCoeff (periodize (fun x => iteratedDirDeriv k Ψ v x)) m
      = (∏ t, (2 * (Real.pi : ℂ) * Complex.I * (m (v t) : ℂ)))
        * UnitAddTorus.mFourierCoeff (periodize Ψ) m := by
  induction k with
  | zero =>
      have hfun : (fun x => iteratedDirDeriv 0 Ψ v x) = Ψ := by
        funext x
        simp [iteratedDirDeriv, iteratedFDeriv_zero_apply]
      rw [hfun]
      simp
  | succ k ih =>
      have hfun : (fun x => iteratedDirDeriv (k + 1) Ψ v x)
          = fun x => fderiv ℝ (fun y => iteratedDirDeriv k Ψ (Fin.tail v) y) x
              (Pi.single (v 0) (1 : ℝ)) :=
        funext fun x => iteratedDirDeriv_succ hΨ k v x
      rw [hfun]
      rw [mFourierCoeff_periodize_fderiv (contDiff_iteratedDirDeriv hΨ k (Fin.tail v))
        (support_iteratedDirDeriv_subset_cube hΨ hsupp k (Fin.tail v)) (v 0) m]
      rw [ih (Fin.tail v)]
      rw [Fin.prod_univ_succ]
      have htail : (∏ t : Fin k, (2 * (Real.pi : ℂ) * Complex.I * (m ((Fin.tail v) t) : ℂ)))
          = ∏ t : Fin k, (2 * (Real.pi : ℂ) * Complex.I * (m (v (Fin.succ t)) : ℂ)) :=
        Finset.prod_congr rfl (fun t _ => rfl)
      rw [htail]
      ring

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem measurable_ioc_rep :
    Measurable (fun z : UnitAddTorus (Fin D) =>
      fun j => (AddCircle.equivIoc 1 0 (z j)).1) :=
  measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin D => (0 : ℝ))).measurable

/-- For a continuous `Φ`, the function `periodize Φ` is in `L²` of the torus. -/
theorem memLp_periodize {Φ : (Fin D → ℝ) → ℂ} (hΦ : Continuous Φ) :
    MemLp (periodize Φ) 2 volume := by
  have haesm : AEStronglyMeasurable (periodize Φ) volume :=
    (hΦ.measurable.comp measurable_ioc_rep).aestronglyMeasurable
  have hK : IsCompact (Set.pi (Set.univ : Set (Fin D)) (fun _ => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hne : (Set.pi (Set.univ : Set (Fin D)) (fun _ => Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨fun _ => (1/2 : ℝ), fun j _ => ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨x₀, hx₀K, hx₀max⟩ := hK.exists_isMaxOn hne hΦ.norm.continuousOn
  apply MemLp.of_bound haesm ‖Φ x₀‖
  apply Filter.Eventually.of_forall
  intro z
  unfold periodize
  exact (Filter.eventually_principal.mp hx₀max) _ (by
    intro j _
    have hj := (AddCircle.equivIoc 1 0 (z j)).2
    exact Set.Ioc_subset_Icc_self (by simpa using hj))

/-- **Parseval for each iterated derivative.** For `Ψ` smooth, the squared moduli of the Fourier
coefficients of the function `periodize (iteratedDirDeriv k Ψ v)` sum to the `L²` norm squared of
that derivative over the unit cube. -/
theorem hasSum_sq_mFourierCoeff_periodize {Ψ : (Fin D → ℝ) → ℂ}
    (hΨ : ContDiff ℝ ∞ Ψ)
    (k : ℕ) (v : Fin k → Fin D) :
    HasSum (fun m => ‖UnitAddTorus.mFourierCoeff
        (periodize (fun x => iteratedDirDeriv k Ψ v x)) m‖ ^ 2)
      (∫ x in {x : Fin D → ℝ | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1},
        ‖iteratedDirDeriv k Ψ v x‖ ^ 2) := by
  have hf := memLp_periodize (contDiff_iteratedDirDeriv hΨ k v).continuous
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (MemLp.toLp _ hf)
  have hcoeff : ∀ i, UnitAddTorus.mFourierCoeff (⇑(MemLp.toLp _ hf)) i
      = UnitAddTorus.mFourierCoeff (periodize (fun x => iteratedDirDeriv k Ψ v x)) i := by
    intro i
    unfold UnitAddTorus.mFourierCoeff
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hf] with t ht
    rw [ht]
  have hint : ∫ t, ‖(⇑(MemLp.toLp _ hf) : UnitAddTorus (Fin D) → ℂ) t‖ ^ 2
      = ∫ t, ‖periodize (fun x => iteratedDirDeriv k Ψ v x) t‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hf] with t ht
    rw [ht]
  simp only [hcoeff] at h
  rw [hint, UnitAddTorus.integral_preimage _ (fun _ => (0 : ℝ))] at h
  have hset : {x : Fin D → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)}
      = {x : Fin D → ℝ | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1} := by
    simp
  rw [hset] at h
  have hbox : (∫ x in {x : Fin D → ℝ | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1},
        ‖periodize (fun x => iteratedDirDeriv k Ψ v x) (fun j => (x j : AddCircle (1 : ℝ)))‖ ^ 2)
      = ∫ x in {x : Fin D → ℝ | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1},
          ‖iteratedDirDeriv k Ψ v x‖ ^ 2 := by
    apply setIntegral_congr_fun
    · exact MeasurableSet.univ_pi' (fun i => measurableSet_Ioc)
    · intro x hx
      change ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1 at hx
      change ‖periodize (fun x => iteratedDirDeriv k Ψ v x)
          (fun j => (x j : AddCircle (1 : ℝ)))‖ ^ 2 = ‖iteratedDirDeriv k Ψ v x‖ ^ 2
      rw [periodize_coe _ x hx]
  rw [hbox] at h
  exact h

private theorem sum_prod_pow {k : ℕ} (a : Fin D → ℝ) :
    ∑ v : Fin k → Fin D, ∏ t, a (v t) = (∑ j, a j) ^ k := by
  calc ∑ v : Fin k → Fin D, ∏ t, a (v t)
      = ∑ v ∈ Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin D))),
          ∏ t, a (v t) := by simp
    _ = ∏ t : Fin k, ∑ j, a j :=
        (Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin D)))
          (fun _ j => a j)).symm
    _ = (∑ j, a j) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Weighted Sobolev energy identity.** For `Ψ` smooth and supported in the open unit cube, the
sum over frequencies of `sobolevWeight (2π)² s m` times the squared modulus of the Fourier
coefficient of the periodisation of `Ψ` equals the sum over orders `k ≤ s` and over ordered tuples
of directions of the `L²` norms squared of the iterated derivatives over the unit cube. -/
theorem hasSum_weight_periodize {Ψ : (Fin D → ℝ) → ℂ}
    (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : Function.support Ψ ⊆ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1))
    (s : ℕ) :
    HasSum (fun m => sobolevWeight ((2 * Real.pi) ^ 2) s m
        * ‖UnitAddTorus.mFourierCoeff (periodize Ψ) m‖ ^ 2)
      (∑ k ∈ Finset.range (s + 1), ∑ v : Fin k → Fin D,
        ∫ x in {x : Fin D → ℝ | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1},
          ‖iteratedDirDeriv k Ψ v x‖ ^ 2) := by
  have hnorm : ∀ (k : ℕ) (v : Fin k → Fin D) (m : Fin D → ℤ),
      ‖UnitAddTorus.mFourierCoeff (periodize (fun x => iteratedDirDeriv k Ψ v x)) m‖ ^ 2
        = (∏ t, ((2 * Real.pi) ^ 2 * ((m (v t) : ℝ)) ^ 2))
          * ‖UnitAddTorus.mFourierCoeff (periodize Ψ) m‖ ^ 2 := by
    intro k v m
    rw [mFourierCoeff_periodize_iteratedDirDeriv hΨ hsupp k v m, norm_mul, mul_pow]
    congr 1
    rw [norm_prod, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro t _
    rw [← Complex.normSq_eq_norm_sq]
    simp only [map_mul, Complex.normSq_ofReal, Complex.normSq_I, Complex.normSq_intCast,
      Complex.normSq_ofNat]
    ring
  have hstep : ∀ k ∈ Finset.range (s + 1),
      HasSum (fun m => ∑ v : Fin k → Fin D,
          (∏ t, ((2 * Real.pi) ^ 2 * ((m (v t) : ℝ)) ^ 2))
            * ‖UnitAddTorus.mFourierCoeff (periodize Ψ) m‖ ^ 2)
        (∑ v : Fin k → Fin D,
          ∫ x in {x : Fin D → ℝ | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1},
            ‖iteratedDirDeriv k Ψ v x‖ ^ 2) := by
    intro k _
    apply hasSum_sum
    intro v _
    exact HasSum.congr_fun (hasSum_sq_mFourierCoeff_periodize hΨ k v)
      (fun m => (hnorm k v m).symm)
  have hsum := hasSum_sum hstep
  apply HasSum.congr_fun hsum
  intro m
  have hweight : ∀ k : ℕ, (∑ v : Fin k → Fin D,
        (∏ t, ((2 * Real.pi) ^ 2 * ((m (v t) : ℝ)) ^ 2))
          * ‖UnitAddTorus.mFourierCoeff (periodize Ψ) m‖ ^ 2)
      = ((2 * Real.pi) ^ 2 * latticeEnergy m) ^ k
          * ‖UnitAddTorus.mFourierCoeff (periodize Ψ) m‖ ^ 2 := by
    intro k
    have hsp : (∑ v : Fin k → Fin D, ∏ t, ((2 * Real.pi) ^ 2 * ((m (v t) : ℝ)) ^ 2))
        = ((2 * Real.pi) ^ 2 * latticeEnergy m) ^ k := by
      have h2 := sum_prod_pow (k := k) (fun j => (2 * Real.pi) ^ 2 * ((m j : ℝ)) ^ 2)
      refine h2.trans ?_
      congr 1
      rw [← Finset.mul_sum]
      rfl
    rw [← Finset.sum_mul, hsp]
  calc sobolevWeight ((2 * Real.pi) ^ 2) s m
          * ‖UnitAddTorus.mFourierCoeff (periodize Ψ) m‖ ^ 2
      = ∑ k ∈ Finset.range (s + 1), ((2 * Real.pi) ^ 2 * latticeEnergy m) ^ k
          * ‖UnitAddTorus.mFourierCoeff (periodize Ψ) m‖ ^ 2 := by
        have hw : sobolevWeight ((2 * Real.pi) ^ 2) s m
            = ∑ k ∈ Finset.range (s + 1), ((2 * Real.pi) ^ 2 * latticeEnergy m) ^ k := rfl
        rw [hw, Finset.sum_mul]
    _ = ∑ k ∈ Finset.range (s + 1), ∑ v : Fin k → Fin D,
          (∏ t, ((2 * Real.pi) ^ 2 * ((m (v t) : ℝ)) ^ 2))
            * ‖UnitAddTorus.mFourierCoeff (periodize Ψ) m‖ ^ 2 :=
        Finset.sum_congr rfl (fun k _ => (hweight k).symm)

end Torus

end MathlibExt.Analysis.Fourier.AddCircleMulti
