/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Complexity.Forrelation

@[expose] public section

namespace MathlibExt.Complexity.ForrelationWanted

open BooleanCube Finset

/-- **Forrelation of two Boolean functions and the Forrelation promise problem.**
For every natural dimension `n`, inputs are subsets of `Fin n`, recording the coordinates
whose bits are `1`; outputs encode the signs `+1` and `-1` by `true` and `false`.
With `N = 2^n`, forrelation is the double Walsh sum divided by `N * sqrt N`, equivalently
the Fourier pairing divided by `sqrt N`, where Fourier coefficients are normalized by `N`.
The Walsh sign `(-1)^|x ∩ y|` is `(-1)^(x · y)`. The absolute value of forrelation is at most one.
Given oracle access to `f` and `g`, the promise problem accepts when `Φ(f,g) ≥ 3/5`
and rejects when `|Φ(f,g)| ≤ 1/100`; inputs outside these regions permit neither answer.
The statement includes `n = 0`.

Sources: Scott Aaronson and Andris Ambainis, "Forrelation: a problem that optimally
separates quantum from classical computing", SIAM Journal on Computing 47(3) (2018),
§1.1.1; STOC (2015); arXiv:1411.5729. Scott Aaronson and Andris Ambainis,
"The need for structure in quantum speedups", Theory of Computing 10 (2014);
arXiv:0911.0996. -/
public theorem_wanted forrelation_specification (n : ℕ) (f g : Finset (Fin n) → Bool) :
    forrelation f g =
      (∑ x ∈ (univ : Finset (Fin n)).powerset,
        ∑ y ∈ (univ : Finset (Fin n)).powerset,
          cubeVal (f x) * (-1 : ℝ) ^ (x ∩ y).card * cubeVal (g y)) /
        (2 ^ n * Real.sqrt (2 ^ n)) ∧
    forrelation f g =
      (∑ y ∈ (univ : Finset (Fin n)).powerset,
        fourierCoeff univ (fun x ↦ cubeVal (f x)) y * cubeVal (g y)) /
        Real.sqrt (2 ^ n) ∧
    (∀ y : Finset (Fin n),
      fourierCoeff univ (fun x ↦ cubeVal (f x)) y =
        (∑ x ∈ (univ : Finset (Fin n)).powerset,
          cubeVal (f x) * (-1 : ℝ) ^ (x ∩ y).card) / 2 ^ n) ∧
    |forrelation f g| ≤ 1 ∧
    (∀ answer : Bool, ForrelationPromise f g answer ↔
      (3 / 5 ≤ forrelation f g ∨ |forrelation f g| ≤ 1 / 100) ∧
        (answer = true ↔ 3 / 5 ≤ forrelation f g))

end MathlibExt.Complexity.ForrelationWanted
