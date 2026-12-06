/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Polynomial.DividedDifferences

/-! # Newton form of the interpolating polynomial -/

open scoped Polynomial

namespace WantedExt.Analysis.NewtonInterpolationWanted

/-- **Newton interpolation.** For distinct real nodes `x₀, …, xₙ` and any real function `f`,
let `aⱼ = f[x₀, …, xⱼ]` be `Lagrange.dividedDifferences` and let `Qⱼ` be the polynomial
interpolating `f` on the prefix `x₀, …, xⱼ`. Each `Qⱼ` has degree at most `j` and matches
the prefix samples. The full interpolant satisfies
`Qₙ(t) = ∑ⱼ aⱼ ∏ᵢ<ⱼ (t - xᵢ)`, and adding node `xⱼ` adds precisely
`aⱼ ∏ᵢ<ⱼ (t - xᵢ)` to `Qⱼ₋₁(t)` for `1 ≤ j ≤ n`.
The zeroth coefficient is `f(x₀)` and the empty product is `1`.

See Doron Levy, *Introduction to Numerical Analysis*, lecture notes, University of Maryland,
version of January 4, 2021, §3.3, construction (3.3) in the proof of Theorem 3.1, and §3.6,
formula (3.24): <https://www.math.umd.edu/~dlevy/resources/notes.pdf>. -/
public theorem_wanted newton_interpolation (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) (f : ℝ → ℝ) :
    let a := (Lagrange.dividedDifferences x hx f).val
    let Q := fun j : Fin (n + 1) => Lagrange.interpolate (Finset.Iic j) x (f ∘ x)
    (∀ j : Fin (n + 1), (Q j).degree ≤ (j.val : WithBot ℕ) ∧
      ∀ i ≤ j, (Q j).eval (x i) = f (x i)) ∧
    (∀ t : ℝ, (Q (Fin.last n)).eval t =
      ∑ j : Fin (n + 1), a j * ∏ i ∈ Finset.Iio j, (t - x i)) ∧
    (∀ (j : Fin n) (t : ℝ), (Q j.succ).eval t =
      (Q j.castSucc).eval t + a j.succ * ∏ i ∈ Finset.Iio j.succ, (t - x i))

end WantedExt.Analysis.NewtonInterpolationWanted
