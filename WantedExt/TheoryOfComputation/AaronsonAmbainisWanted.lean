/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.Defs

/-!
# The Aaronson-Ambainis conjecture on influential variables of bounded polynomials

The conjecture is registered here as a `theorem_wanted`, stated with the
Boolean-cube interface of `MathlibExt.Analysis.Fourier.BooleanCubeInfluence`:
`BoolCube n` for `{±1}ⁿ`, `MultilinearDegreeLE` for the degree bound,
`boolInfluence` for `Infᵢ` and `boolVariance` for `Var`.
-/

@[expose] public section

namespace Cslib.AaronsonAmbainisWanted

open BooleanCube

/-- **The Aaronson-Ambainis conjecture.** There are universal constants `c, C > 0`
such that for every `d ≥ 1` and every `n ≥ 1`, every multilinear polynomial
`p : {±1}ⁿ → [0, 1]` of degree at most `d` has a variable `i` with influence
`Infᵢ(p) = 𝔼ₓ[(p(x) - p(x^{⊕i}))²] / 4 ≥ c (Var[p] / d)^C`, where `x^{⊕i}` is `x`
with its `i`-th coordinate flipped, and the expectation and variance are uniform
over the cube.

Source: Scott Aaronson, Andris Ambainis, "The need for structure in quantum
speedups", Theory of Computing 10 (2014); arXiv:0911.0996. -/
public theorem_wanted aaronson_ambainis_influence_conjecture :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (d : ℕ), 1 ≤ d →
        ∀ (n : ℕ), 0 < n →
          ∀ (p : BoolCube n → ℝ),
            (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) →
            MultilinearDegreeLE n p d →
            ∃ i : Fin n, c * Real.rpow (boolVariance p / (d : ℝ)) C ≤ boolInfluence p i

end Cslib.AaronsonAmbainisWanted
