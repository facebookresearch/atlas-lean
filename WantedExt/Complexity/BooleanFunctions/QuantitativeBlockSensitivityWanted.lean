/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/SensitivitySeparation.lean` (OpenAI, openai/math,
revision 3344da59991ed94f9ba711217b29c1d760badfa6), lines 30–35.
The source file supplies no separate copyright or individual author notice.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.BooleanCubeSensitivity

/-!
# Quantitative separation of block sensitivity and sensitivity

## References

OpenAI, [*A superquadratic separation between sensitivity and block sensitivity*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-superquadratic-separation-between-sensitivity-and-block-sensitivity-September-25-2026/paper.pdf),
September 25, 2026, Theorem 1.1, p. 2, and its proof, pp. 8–9, equation (10).
The Lean statement is adapted from the
[pinned comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SensitivitySeparation.lean#L30-L35).
-/

namespace BooleanCube

/-- **Quantitative separation of block sensitivity and sensitivity.** For each
positive integer $d$ there is a nonconstant total Boolean function on a positive-dimensional cube
that is false at the zero input and has $\operatorname{bs}(f)/s(f)^2 \ge 2^d/(4(d+2)^2)$.
Both sensitivities are maxima over all inputs, and the quotient is real. -/
public theorem_wanted quantitative_blockSensitivity_separation (d : ℕ) (hd : 1 ≤ d) :
    ∃ n : ℕ, ∃ f : BoolCube n → Bool,
      0 < n ∧ f (fun _ => false) = false ∧
      (∃ x y, f x ≠ f y) ∧
      (2 : ℝ) ^ d / (4 * ((d : ℝ) + 2) ^ 2) ≤
        (blockSensitivity f : ℝ) / (sensitivity f : ℝ) ^ 2

end BooleanCube
