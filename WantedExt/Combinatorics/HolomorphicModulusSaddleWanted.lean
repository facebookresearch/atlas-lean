/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

namespace WantedExt.Combinatorics.HolomorphicModulusSaddleWanted

/-- **Saddle of a holomorphic modulus.** For `F : ℂ → ℂ` holomorphic on `s`
(`DifferentiableOn ℂ F s`) with `s` open (`IsOpen s`), `IsHolomorphicModulusSaddle F s ζ p`
is the predicate on the given point `ζ` stating that `ζ` is a saddle of `|F|` of
multiplicity `p`: `P` holds exactly when `ζ ∈ s`, `1 ≤ p`, `F ζ ≠ 0`,
`iteratedDeriv j F ζ = 0` for all `1 ≤ j ≤ p`, and `iteratedDeriv (p + 1) F ζ ≠ 0`.
Multiplicity `1` is called simple and multiplicity `2` is called double.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed.,
Cambridge University Press, 2009, §VIII.1, classification preceding Eq. (2), p. 543, and
multiplicity paragraph before Theorem VIII.1, p. 545, <https://ac.cs.princeton.edu/home/AC.pdf>. -/
public def_wanted IsHolomorphicModulusSaddle (F : ℂ → ℂ) (s : Set ℂ) (ζ : ℂ) (p : ℕ) :
    { P : Prop //
      P ↔ (IsOpen s ∧ ζ ∈ s ∧ DifferentiableOn ℂ F s ∧ 1 ≤ p ∧ F ζ ≠ 0 ∧
        (∀ j, 1 ≤ j → j ≤ p → iteratedDeriv j F ζ = 0) ∧
        iteratedDeriv (p + 1) F ζ ≠ 0) }

end WantedExt.Combinatorics.HolomorphicModulusSaddleWanted
