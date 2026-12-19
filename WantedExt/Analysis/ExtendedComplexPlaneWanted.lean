/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

namespace WantedExt.Analysis.ExtendedComplexPlaneWanted

open scoped OnePoint

/-- A partial arithmetic on the extended complex plane: three partial binary operations, addition,
multiplication and division, each returning a value or undefined. -/
structure PartialArithmetic where
  add : OnePoint ℂ → OnePoint ℂ → Option (OnePoint ℂ)
  mul : OnePoint ℂ → OnePoint ℂ → Option (OnePoint ℂ)
  div : OnePoint ℂ → OnePoint ℂ → Option (OnePoint ℂ)

/-- **Extended complex plane.** The carrier is `OnePoint ℂ = ℂ ∪ {∞}`. Its partial
arithmetic returns `some z` exactly when the result is defined and equal to `z`, and
`none` when it is undefined. For finite `a, b`, addition and multiplication return
`↑(a + b)` and `↑(a * b)`, and division returns `↑(a / b)` when `b ≠ 0`.
For every finite `a`, `∞ + a = a + ∞ = ∞` and `a / ∞ = 0`. For `a ≠ 0`,
`∞ * a = a * ∞ = ∞` and `a / 0 = ∞`; also `∞ * ∞ = ∞`.
The expressions `∞ + ∞`, `∞ * 0`, `0 * ∞`, `0 / 0`, and every division
with infinite numerator are undefined. These conditions specify all inputs of
the three partial operations.

The carrier is also called the Riemann sphere or the complex projective line `ℂP¹`;
its projective-line realization is given by the existing `OnePoint.equivProjectivization`.

Source: Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka,
*A First Course in Complex Analysis*, edition 1.6 (August 2025), Definition 3.2.4
and the following paragraph, §3.2, p. 42,
[open textbook](https://matthbeck.github.io/papers/complex.pdf). -/
def_wanted extendedComplexPlane :
    {ops : PartialArithmetic //
      (∀ a b : ℂ, ops.add (a : OnePoint ℂ) (b : OnePoint ℂ) =
        some ((a + b : ℂ) : OnePoint ℂ)) ∧
      (∀ a : ℂ, ops.add ∞ (a : OnePoint ℂ) = some ∞) ∧
      (∀ a : ℂ, ops.add (a : OnePoint ℂ) ∞ = some ∞) ∧
      ops.add ∞ ∞ = none ∧
      (∀ a b : ℂ, ops.mul (a : OnePoint ℂ) (b : OnePoint ℂ) =
        some ((a * b : ℂ) : OnePoint ℂ)) ∧
      (∀ a : ℂ, a ≠ 0 → ops.mul ∞ (a : OnePoint ℂ) = some ∞) ∧
      (∀ a : ℂ, a ≠ 0 → ops.mul (a : OnePoint ℂ) ∞ = some ∞) ∧
      ops.mul ∞ ((0 : ℂ) : OnePoint ℂ) = none ∧
      ops.mul ((0 : ℂ) : OnePoint ℂ) ∞ = none ∧
      ops.mul ∞ ∞ = some ∞ ∧
      (∀ a b : ℂ, b ≠ 0 → ops.div (a : OnePoint ℂ) (b : OnePoint ℂ) =
        some ((a / b : ℂ) : OnePoint ℂ)) ∧
      (∀ a : ℂ, ops.div (a : OnePoint ℂ) ∞ = some ((0 : ℂ) : OnePoint ℂ)) ∧
      (∀ a : ℂ, a ≠ 0 →
        ops.div (a : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) = some ∞) ∧
      ops.div ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) = none ∧
      (∀ z : OnePoint ℂ, ops.div ∞ z = none)}

end WantedExt.Analysis.ExtendedComplexPlaneWanted
