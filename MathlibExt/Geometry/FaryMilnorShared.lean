/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Euclidean 3-space and the velocity of a space curve, for the Fáry–Milnor theorem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.FaryMilnor` — fary_milnor
(manifest `manifests/problems/fary_milnor.toml`, rev 1, submitter Kim Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Geometry.FaryMilnorWanted` namespace.
Mathematical statements are unchanged. Source: I. Fáry, 'Sur la courbure totale d'une courbe gauche faisant un nœud', Bull. Soc. Math. France 77 (1949) 128–138; J. Milnor, 'On the total curvature of knots', Ann. of Math. (2) 52 (1950) 248–257. §161 in O. Knill, *Some Fundamental Theorems in Mathematics* (https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).

The two definitions here were moved unchanged out of `WantedExt/Geometry/FaryMilnorWanted.lean`, so
that proved libraries can use them.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean 3-space and velocity of space curves

The ambient space `Space` and the `velocity` of a curve used by the Fáry–Milnor statement and
by the tangent-plane statement for surfaces.
-/

@[expose] public section

namespace MathlibExt.Geometry.FaryMilnorWanted
namespace Geometry
namespace FaryMilnorProblem

noncomputable section

set_option linter.dupNamespace false in
/-- **Euclidean 3-space for the Fáry–Milnor theorem.** Euclidean 3-space is the real vector
space $\mathbb{R}^3$ with the Euclidean inner product and norm. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

set_option linter.dupNamespace false in
/-- **Velocity of a space curve.** For a curve $r \colon \mathbb{R} \to \mathbb{R}^3$ and a real
number $t$, the velocity of $r$ at $t$ is its derivative $r'(t)$, taken to be $0$ when $r$ is not
differentiable at $t$. -/
def velocity (r : ℝ → Space) (t : ℝ) : Space :=
  deriv r t

end

end FaryMilnorProblem
end Geometry
end MathlibExt.Geometry.FaryMilnorWanted
