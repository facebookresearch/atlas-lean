/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`MetricCodes.lean` (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portions: the statements of `exists_nextLevel_strict_refinement` and
`exists_sameLevel_opening_strict_refinement`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Spherical.SphericalCodeObjectives

@[expose] public section

namespace MathlibExt.Geometry.SphericalCodeHierarchy

/-- **Next-level strict refinement from a positive final coordinate.** Let
$a_0>b_0>a_1>\cdots>b_{r-1}>a_r>0$ be interlacing real arrays at level $r$. There are
interlacing arrays $A_0>B_0>A_1>\cdots>B_r>A_{r+1}\ge 0$ at level $r+1$ whose spectral
objective is strictly larger and whose entropy objective is strictly smaller:
$$
\Gamma(a,b)<\Gamma(A,B),\qquad \Phi(A,B)<\Phi(a,b).
$$

Claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`),
`MetricCodes.lean` L37433–L37475; Chapter 2 of *Ten Advances in Mathematics and Theoretical
Computer Science* states it as Proposition 7.3(2) (p. 61). Proposition 7.3(2) also pins the new
terminal outer coordinate to zero; this statement does not, so it is weaker. The source is a
preprint.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean#L37433-L37475 -/
public theorem_wanted exists_nextLevel_strict_refinement {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hlast : 0 < a (Fin.last r)) :
    ∃ (A : Fin (r + 2) → ℝ) (B : Fin (r + 1) → ℝ),
      Interlacing A B ∧ gamma a b < gamma A B ∧ phi A B < phi a b

/-- **Same-level strict opening from a zero final coordinate.** At a positive level $r$, let
$a_0>b_0>a_1>\cdots>b_{r-1}>a_r=0$ be interlacing real arrays. There is an outer array
$A=(A_0,\ldots,A_r)$ with $A_r>0$ such that $(A,b)$ still interlaces, its spectral objective
is strictly larger, and its entropy objective is strictly smaller:
$$
\Gamma(a,b)<\Gamma(A,b),\qquad \Phi(A,b)<\Phi(a,b).
$$

Claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`),
`MetricCodes.lean` L38134–L38156; Chapter 2 of *Ten Advances in Mathematics and Theoretical
Computer Science* states it as Proposition 7.3(1) (p. 61). Proposition 7.3(1) permits both arrays
to change, and its proof contracts both; this statement keeps the stabilizer array $b$ fixed, so it
is stronger. The source is a preprint.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean#L38134-L38156 -/
public theorem_wanted exists_sameLevel_opening_strict_refinement {r : ℕ}
    (hr : 0 < r) {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hzero : a (Fin.last r) = 0) :
    ∃ A : Fin (r + 1) → ℝ,
      0 < A (Fin.last r) ∧ Interlacing A b ∧
        gamma a b < gamma A b ∧ phi A b < phi a b

end MathlibExt.Geometry.SphericalCodeHierarchy
