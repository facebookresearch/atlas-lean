/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Gleason's theorem (finite-dimensional), Gleason's theorem (separable Hilbert space)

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Analysis.Gleason` — gleason_theorem_finite (manifest `manifests/problems/gleason_theorem_finite.toml`, rev 1, submitter Kim Morrison, status archived); gleason_theorem_separable (manifest `manifests/problems/gleason_theorem_separable.toml`, rev 1, submitter Kim Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Analysis.GleasonWanted` namespace. Mathematical
statements are unchanged. Source: A. M. Gleason, Measures on the closed subspaces of a Hilbert space, J. Math. Mech. 6 (1957), 885-893. A. M. Gleason, Measures on the closed subspaces of a Hilbert space, J. Math. Mech. 6 (1957), 885-893.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.InnerProductSpace.Gleason.Finite

@[expose] public section

namespace MathlibExt.Analysis.GleasonWanted
namespace Analysis

/- **Gleason's theorem**, separable Hilbert space version (Gleason's original 1957
formulation). For a separable complex Hilbert space `H` of dimension at least `3`, every
frame function on the unit sphere of `H` is given by `x ↦ re ⟨x, ρ x⟩` for some positive
bounded operator `ρ`. (The Lean conclusion does not separately assert trace-class /
`Tr ρ = 1`; see the file docstring.) -/
/-- **Gleason's theorem for separable Hilbert spaces.** Let $H$ be a separable complex Hilbert
space whose dimension over $\mathbb{C}$ is at least $3$, and let $f$ be a frame function on the
unit sphere of $H$. Then there is a positive continuous linear operator $\rho$ on $H$ such that
$f(x) = \operatorname{Re} \langle x, \rho x \rangle$ for every unit vector $x$ in $H$.

The statement does not assert that $\rho$ is trace class with trace $1$, nor that $\rho$ is
unique.

Source: A. M. Gleason, Measures on the closed subspaces of a Hilbert space, J. Math. Mech. 6 (1957),
885-893. Via leanprover/lean-eval@38361be, problem `gleason_theorem_separable`. -/
public theorem_wanted gleason_theorem_separable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hdim : 3 ≤ Module.rank ℂ H)
    (f : SphereFrameFunction H) :
    ∃ ρ : H →L[ℂ] H,
      ContinuousLinearMap.IsPositive ρ ∧
      ∀ x : Metric.sphere (0 : H) 1,
        f.f x = (inner ℂ (x : H) (ρ (x : H))).re

end Analysis

end MathlibExt.Analysis.GleasonWanted
