/-
# Nielsen and Chuang, Chapter 7: finite-field statements from AxQM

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
taken from Axiomatic-AI/AxQM at commit 2ccf167efca86eb5164f1df8cedb72b84626b479 (branch
`independent`), "AxQM, a proof-synthesis benchmark for quantum computing and quantum
information, Copyright (c) 2026 Axiomatic AI", whose source files carry the header "Copyright
(c) 2026 Axiomatic_AI. All rights reserved. Released under Apache 2.0 license as described in
the file LICENSE. Authors: Winston Yin, Frank Koppens." Files:
`AxQM/ToMathlib/FieldTheory/Finite/GeneratorMulPermutation.lean`. AxQM's NOTICE file states that
each task is a Lean 4 statement of a result or exercise from *Quantum Computation and Quantum
Information* by Michael A. Nielsen and Isaac L. Chuang (Cambridge University Press), cited by
item number, that the book is not reproduced and no passage of it is quoted, and that rights in
the book remain with its rights holders; the attribution notices of that NOTICE file that
pertain to this file are reproduced in `WantedExt/Sources/AxQM.md`. Changes made: each `theorem
… := sorry` became a Batteries `theorem_wanted`, renamed to the unqualified name shown and
placed in namespace `MathlibExt.QuantumInformation.NielsenChuang.Chapter7Wanted` (the source
namespace is opened instead of entered); each statement keeps its source context in its own
section; `import`s are replaced by `public import Mathlib`; the statement opens `Matrix` and
`Matrix.TransvectionStruct` as its source file does. Mathematical statements are unchanged.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.QuantumInformation.NielsenChuang.Chapter7Wanted

section
open Equiv
open GaloisField
open Matrix Matrix.TransvectionStruct in
/-- **N&C Problem 7.1 (Efficient temporal labeling), affirmative answer with the efficiency bound.**
For `n ≥ 2` there is an `𝔽₂`-linear permutation `L` of `GF(2ⁿ)`, a basis `b` of `GF(2ⁿ)` over `𝔽₂`
(indexed by `Fin n`, since `GF(2ⁿ)` is `n`-dimensional), and a list `T` of transvections with

* `L` **fixes `0`** and **cyclically permutes the `2ⁿ − 1` non-zero elements** (`IsCycle`,
  transitive on the non-zeros), and
* the matrix of `L` in the basis `b` equal to the product of the transvections in `T`, with
  `T.length ≤ 2n²`.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Problem 7.1;
formalized by Axiomatic AI as `GaloisField.exists_linear_isCycle_perm_transvecCount` in
`AxQM/ToMathlib/FieldTheory/Finite/GeneratorMulPermutation.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band moderate).
-/
public theorem_wanted exists_linear_isCycle_perm_transvecCount (n : ℕ) (hn : 2 ≤ n) :
    ∃ (L : GaloisField 2 n ≃ₗ[ZMod 2] GaloisField 2 n)
      (b : Module.Basis (Fin n) (ZMod 2) (GaloisField 2 n))
      (T : List (TransvectionStruct (Fin n) (ZMod 2))),
      L 0 = 0 ∧ Equiv.Perm.IsCycle L.toEquiv ∧
        (∀ x y : GaloisField 2 n, x ≠ 0 → y ≠ 0 → ∃ k : ℕ, (L.toEquiv ^ k) x = y) ∧
        LinearMap.toMatrix b b L.toLinearMap = (T.map toMatrix).prod ∧ T.length ≤ 2 * n ^ 2
end

end MathlibExt.QuantumInformation.NielsenChuang.Chapter7Wanted
