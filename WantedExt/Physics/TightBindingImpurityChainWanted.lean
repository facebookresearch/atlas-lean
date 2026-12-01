/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Tight-binding chain with a single impurity site -/

open Complex Set
open scoped ComplexInnerProductSpace

namespace WantedExt.Physics

/-- Let `E₀ : ℝ`, `A > 0` and `F : ℝ`. For a sequence `a : ℤ → ℂ` of amplitudes put
`H F a n = (E₀ + F * δ n 0) * a n - A * (a (n + 1) + a (n - 1))`, where `δ n 0` is `1` for `n = 0`
and `0` otherwise: the nearest-neighbour tight-binding Hamiltonian on the integer lattice with site
energy `E₀` and hopping amplitude `A`, except that the site at the origin has energy `E₀ + F`. It
acts on all amplitude sequences. Then:

1. `H F` restricts to a bounded self-adjoint operator `T` on `ℓ²(ℤ)` (`lp (fun _ : ℤ => ℂ) 2`), that
   is, there is a continuous linear `T` with `⇑(T a) = H F ⇑a` for every `a`, `T` is self-adjoint,
   and `‖T - E₀ • 1‖ ≤ 2 * A + |F|`;
2. for `F = 0`, lattice spacing `b > 0` and every real `k`, the plane wave `n ↦ exp (i * k * n * b)`
   is a formal solution of energy `E₀ - 2 * A * cos (k * b)`, that is, it is mapped by `H 0` to this
   multiple of itself, and these energies sweep out exactly the band `[E₀ - 2 * A, E₀ + 2 * A]`.

A formal solution of energy `E` is a sequence `a` with `H F a = E • a`, and an eigenvector is a
formal solution in `ℓ²(ℤ)` that is not zero; with lattice spacing `b`, site `n` sits at `n * b`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume III,
New Millennium Edition, Sections 13-1, 13-2 and 13-6, Eq. (13.28). -/
public theorem_wanted tightBinding_impurityChain {E₀ A : ℝ} (hA : 0 < A) :
    let H : ℝ → (ℤ → ℂ) → ℤ → ℂ := fun F a n =>
      (↑E₀ + ↑F * (if n = 0 then 1 else 0)) * a n - ↑A * (a (n + 1) + a (n - 1))
    (∀ F : ℝ, ∃ T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
      (∀ a : lp (fun _ : ℤ => ℂ) 2, ⇑(T a) = H F ⇑a) ∧ IsSelfAdjoint T ∧
        ‖T - (E₀ : ℂ) • ContinuousLinearMap.id ℂ _‖ ≤ 2 * A + |F|) ∧
    (∀ (b k : ℝ), 0 < b →
      H 0 (fun n : ℤ => exp (↑(k * n * b) * Complex.I)) =
        (↑(E₀ - 2 * A * Real.cos (k * b)) : ℂ) • fun n : ℤ => exp (↑(k * n * b) * Complex.I)) ∧
    ∀ b : ℝ, 0 < b →
      Set.range (fun k : ℝ => E₀ - 2 * A * Real.cos (k * b)) = Icc (E₀ - 2 * A) (E₀ + 2 * A)

end WantedExt.Physics
