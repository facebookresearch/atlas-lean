/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Spencer-Szemerédi-Trotter unit-distance upper bound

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Combinatorics.UnitDistanceUpperBound` —
unit_distance_upper_bound (manifest `manifests/problems/unit_distance_upper_bound.toml`, rev 1,
submitter Kim Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Combinatorics.UnitDistanceUpperBoundWanted`
namespace. Mathematical
statements are unchanged. Source: J. Spencer, E. Szemerédi, W. T. Trotter Jr., *Unit distances in
the Euclidean plane*, in Graph Theory and Combinatorics (Cambridge 1983), Academic Press, 1984.
Short crossing-number proof: L. A. Székely, *Crossing numbers and hard Erdős problems in discrete
geometry*, Combin. Probab. Comput. 6 (1997). Best constant: P. Ágoston, D. Pálvölgyi, *An improved
constant factor for the unit distance problem*, Studia Sci. Math. Hungar. 59 (2022).
-/
module

public import MathlibExt.Combinatorics.UnitDistanceUpperBound

/-!
# The Erdős unit-distance problem in the plane

`unitDist` and the Spencer–Szemerédi–Trotter bound `unit_distance_upper_bound` are proved in
`MathlibExt.Combinatorics.UnitDistanceUpperBound`, under their names in the
`MathlibExt.Combinatorics.UnitDistanceUpperBoundWanted.Combinatorics` namespace, and this module
re-exports them.
-/
