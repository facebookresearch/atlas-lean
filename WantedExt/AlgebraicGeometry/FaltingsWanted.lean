/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Faltings' theorem (Mordell conjecture)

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.AlgebraicGeometry.Faltings` —
faltings (manifest `manifests/problems/faltings.toml`, rev 1, submitter Junyan Xu,
status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.AlgebraicGeometry.FaltingsWanted` namespace.
Mathematical statements are unchanged. Source:
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.FunctionFieldGenus
public import Mathlib.AlgebraicGeometry.Scheme

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.FaltingsWanted
/-!
# Faltings' theorem (Mordell conjecture)

This file defines basic objects associated to function fields of one variable following
[Stichtenoth] just enough to state Faltings' theorem.

The repository https://github.com/vaca22/riemann-roch-function-fields contains more
advanced development of the theory of function fields.

[Stichtenoth] Henning Stichtenoth, *Algebraic Function Fields and Codes*, Second Edition.
-/

namespace AlgebraicGeometry.Faltings

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/- Every function field of genus at least 2 (equivalently, every curve of geometric genus
at least 2) over a number field has only finitely many rational points.
Note: if K is not the full constant field of F/K then there are no rational points, because
every place contains the full constant field. -/
/-- **Faltings' theorem (Mordell conjecture).** Let $K$ be a number field and $F$ a function
field over $K$, that is, a finite extension of the rational function field $K(t)$. If the genus
of $F/K$ is at least $2$, then $F/K$ has only finitely many places of degree one, that is,
places $P$ whose residue field (the quotient of the valuation ring of $P$ by its maximal ideal)
has dimension $1$ over $K$.

Source: see manifest Via leanprover/lean-eval@38361be, problem `faltings`. -/
public theorem_wanted faltings [NumberField K] [BundledFunctionField K F] :
    2 ≤ genus K F →
    {v : Place K F | Module.rank K (IsLocalRing.ResidueField v) = 1}.Finite

end AlgebraicGeometry.Faltings

end MathlibExt.AlgebraicGeometry.FaltingsWanted
