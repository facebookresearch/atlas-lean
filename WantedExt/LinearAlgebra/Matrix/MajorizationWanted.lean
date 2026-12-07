/-
# Majorization: restated AxQM statements (Nielsen and Chuang, Chapter 12)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4): the statements below are
restated from Axiomatic-AI/AxQM at commit 2ccf167efca86eb5164f1df8cedb72b84626b479 (branch
`independent`), "AxQM, a proof-synthesis benchmark for quantum computing and quantum information,
Copyright (c) 2026 Axiomatic AI", whose source files carry the header "Copyright (c) 2026
Axiomatic_AI. All rights reserved. Released under Apache 2.0 license as described in the file
LICENSE. Authors: Winston Yin, Frank Koppens." Files:
`AxQM/ToMathlib/Analysis/Convex/Majorization.lean`,
`AxQM/ToMathlib/Analysis/Matrix/HermitianMajorization.lean`. AxQM's NOTICE file states that each
task is a Lean 4 statement of a result or exercise from *Quantum Computation and Quantum
Information* by Michael A. Nielsen and Isaac L. Chuang (Cambridge University Press), cited by item
number, that the book is not reproduced and no passage of it is quoted, and that rights in the book
remain with its rights holders; the attribution notices of that NOTICE file that pertain to this
file are reproduced in `WantedExt/Sources/AxQM.md`. Changes made: statements restated on Mathlib
definitions (`Matrix.IsHermitian.eigenvalues`, `Matrix.unitaryGroup`, `Equiv.Perm.permMatrix`) with
AxQM's `Majorize` written out; each AxQM `theorem ... := sorry` became a Batteries `theorem_wanted`
in namespace `MathlibExt.LinearAlgebra.Matrix.MajorizationWanted`; each docstring's `Lean variant:`
sentence records how the statement differs from AxQM's.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import MathlibExt.LinearAlgebra.Matrix.MajorizationPermutations
public import MathlibExt.LinearAlgebra.Matrix.UhlmannMajorization

/-!
# Majorization: compatibility imports

Both the permutation-mixture theorem and Uhlmann's theorem retain their original public names.
-/
