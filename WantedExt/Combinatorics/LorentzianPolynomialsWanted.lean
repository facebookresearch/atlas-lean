/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lorentzian polynomials

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This module re-exports the definitions of `MathlibExt.Combinatorics.LorentzianPolynomials` and the
statement `theorem_2_25`, which is now proved in `MathlibExt.Combinatorics.Lorentzian.Closure`.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Combinatorics.LorentzianPolynomials`,
problem `annals_lorentzian_polynomials` (manifest
`manifests/problems/annals_lorentzian_polynomials.toml`, rev 1, submitter Justus Springer),
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: placed the declarations in the
`MathlibExt.Combinatorics.LorentzianPolynomialsWanted` namespace and moved the definitions to
`MathlibExt.Combinatorics.LorentzianPolynomials`, where the body of `IsMConvex` refers to the
identical general predicate `MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex`
(definitionally the same condition). The statement `theorem_2_25` and its docstring moved to
`MathlibExt.Combinatorics.Lorentzian.Closure`, where it is proved. Mathematical statements are
unchanged. Source: P. Brändén and J. Huh, `Lorentzian polynomials`, Annals of Math, 192 (3) 2020.
Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2020-192-3-LorentzianPolynomials.lean
-/
module

public import MathlibExt.Combinatorics.LorentzianPolynomials
public import MathlibExt.Combinatorics.Lorentzian.Closure

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianPolynomialsWanted
/-!
# Main Statement from Lorentzian polynomials

We formalise the statement of the main result from P. Brändén and J. Huh,
`Lorentzian polynomials`, Annals of Math, 192 (3) 2020. The main result, `theorem_2_25`, is proved
in `MathlibExt.Combinatorics.Lorentzian.Closure`.
-/

end MathlibExt.Combinatorics.LorentzianPolynomialsWanted
