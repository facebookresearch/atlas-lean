/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Mountain Pass Theorem (Ambrosetti–Rabinowitz 1973)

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Analysis.MountainPass` — mountain_pass (manifest `manifests/problems/mountain_pass.toml`, rev 1, submitter Kim Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
placed the declarations in the `MathlibExt.Analysis.MountainPassWanted` namespace, and then
proved `mountain_pass` and moved it, together with `IsCriticalPoint`, `PalaisSmale`,
`MountainRange` and `mountainPassLevel`, to `MathlibExt.Analysis.MountainPass`, which this
module now re-exports. Mathematical
statements are unchanged. Source: A. Ambrosetti and P.H. Rabinowitz, 'Dual variational methods in critical point theory and applications', J. Funct. Anal. 14 (1973) 349–381. Listed as §119 in O. Knill, *Some Fundamental Theorems in Mathematics* (https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.Analysis.MountainPass

/-!
# Mountain Pass Theorem (Ambrosetti–Rabinowitz 1973)

A `C¹` functional `f` on a real Banach space `E` satisfying the
Palais–Smale compactness condition and having a *mountain range*
geometry separating two points `a, b` admits a critical point at the
mini-max level `c = inf_γ sup_t f(γ t)`, and `c ≥ ε > 0`.
Ambrosetti–Rabinowitz 1973. The statement is listed as §119 in Knill's
*Some Fundamental Theorems in Mathematics*.

This module re-exports the proved statement, together with the
definitions that moved with it, from `MathlibExt.Analysis.MountainPass`,
along with its other imports `Batteries.Util.ProofWanted` and `Mathlib`.

Knill writes the far point condition as "`f(b) ≤ 0` for some `|b| > ε`".
The radius of the sphere is `r`, not `ε`, so `|b| > ε` is a
transcription slip for `r < ‖b − a‖`. The faithful condition encoded
in the proved statement is the translated Ambrosetti–Rabinowitz
geometry: `f a = 0`, `f ≥ ε` on `Metric.sphere a r`, and `r < ‖b − a‖`.
-/
