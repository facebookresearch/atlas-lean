/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Tight-binding chain with a single impurity site -/

namespace WantedExt.Physics

open scoped lp

/-- An electron on an integer lattice has site energy `E₀`, hopping amplitude `A > 0`, and
an impurity energy shift `F` at the origin, with unchanged hopping to and from the impurity.
The coordinate Hamiltonian `H A F` is complex linear on all amplitude sequences, preserves
square summability, and restricts to a bounded self-adjoint operator `T` on `ℓ²(ℤ, ℂ)` with
`‖T - E₀ I‖ ≤ 2 A + |F|`.

A formal solution at real energy `E` satisfies `H A F a = E • a`; an eigenvector is precisely
a nonzero square-summable formal solution. For lattice spacing `b > 0`, site `n` has position
`x n = n b`. When `F = 0`, every real wavenumber `k` gives the formal plane-wave solution
`exp (I k n b)` at energy `E₀ - 2 A cos (k b)`, and these energies range over
`[E₀ - 2 A, E₀ + 2 A]`. Multiplying amplitudes by `(-1)^n` reverses the hopping sign while
preserving the site energies, justifying the positive hopping convention.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume III, New Millennium Edition, Sections 13-1, 13-2 and 13-6, especially Eq. (13.28),
https://www.feynmanlectures.caltech.edu/III_13.html#Ch13-S6. -/
public theorem_wanted tightBindingChain_singleImpurity (E₀ A F b : ℝ)
    (hA : 0 < A) (hb : 0 < b) :
    let δ : ℤ → ℝ := fun n => if n = 0 then 1 else 0
    let H : ℝ → ℝ → (ℤ → ℂ) → ℤ → ℂ := fun J G a n =>
      ((E₀ + G * δ n : ℝ) : ℂ) * a n - (J : ℂ) * (a (n + 1) + a (n - 1))
    let formalSolution : ℝ → ℝ → (ℤ → ℂ) → Prop := fun G E a =>
      H A G a = (E : ℂ) • a
    let eigenvector : ℝ → (ℤ → ℂ) → Prop := fun E a =>
      formalSolution F E a ∧ Memℓp a 2 ∧ a ≠ 0
    let x : ℤ → ℝ := fun n => (n : ℝ) * b
    let planeWave : ℝ → ℤ → ℂ := fun k n => Complex.exp (((k * x n : ℝ) : ℂ) * Complex.I)
    let energy : ℝ → ℝ := fun k => E₀ - 2 * A * Real.cos (k * b)
    let alternating : (ℤ → ℂ) → ℤ → ℂ := fun a n => (-1 : ℂ) ^ n * a n
    (∃ L : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ), ∀ a : ℤ → ℂ, L a = H A F a) ∧
    (∀ a : ℤ → ℂ, Memℓp a 2 → Memℓp (H A F a) 2) ∧
    (∃ T : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ),
      (∀ (a : ℓ²(ℤ, ℂ)) (n : ℤ), (T a) n = H A F (fun m => a m) n) ∧
      IsSelfAdjoint T ∧
      ‖T - (E₀ : ℂ) • ContinuousLinearMap.id ℂ ℓ²(ℤ, ℂ)‖ ≤ 2 * A + |F|) ∧
    (∀ (E : ℝ) (a : ℤ → ℂ),
      eigenvector E a ↔ H A F a = (E : ℂ) • a ∧ Memℓp a 2 ∧ a ≠ 0) ∧
    (∀ k : ℝ, formalSolution 0 (energy k) (planeWave k)) ∧
    Set.range energy = Set.Icc (E₀ - 2 * A) (E₀ + 2 * A) ∧
    (∀ a : ℤ → ℂ, H (-A) F (alternating a) = alternating (H A F a))

end WantedExt.Physics
