/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Connective constant of the honeycomb lattice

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Combinatorics.HoneycombConnectiveConstant` — honeycomb_connective_constant (manifest `manifests/problems/honeycomb_connective_constant.toml`, rev 1, submitter Kim Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Combinatorics.HoneycombConnectiveConstantWanted` namespace. Mathematical
statements are unchanged. Source: H. Duminil-Copin and S. Smirnov, 'The connective constant of the honeycomb lattice equals sqrt(2 + sqrt 2)', Ann. of Math. 175 (2012), 1653-1665, https://doi.org/10.4007/annals.2012.175.3.14.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.Combinatorics.HoneycombConnectiveConstant

@[expose] public section

namespace MathlibExt.Combinatorics.HoneycombConnectiveConstantWanted
namespace Combinatorics.HoneycombConnectiveConstant

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- `decide` enumerates all `3 ^ 6` direction words in the elaborator.
/-- **Six-step self-avoiding walks on the honeycomb lattice.** There are exactly $90$
self-avoiding walks with $6$ steps on the honeycomb lattice starting at a fixed vertex.

Six is the first length at which a walk can close a hexagon. -/
theorem walkCount_six : walkCount 6 = 90 := by
  decide

end Combinatorics.HoneycombConnectiveConstant

end MathlibExt.Combinatorics.HoneycombConnectiveConstantWanted
