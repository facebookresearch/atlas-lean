/-
# Nielsen and Chuang, Chapter 12: probability statements from AxQM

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
`AxQM/ToMathlib/InformationTheory/RandomSamplingErrorBound.lean`. AxQM's NOTICE file states that
each task is a Lean 4 statement of a result or exercise from *Quantum Computation and Quantum
Information* by Michael A. Nielsen and Isaac L. Chuang (Cambridge University Press), cited by
item number, that the book is not reproduced and no passage of it is quoted, and that rights in
the book remain with its rights holders; the attribution notices of that NOTICE file that
pertain to this file are reproduced in `WantedExt/Sources/AxQM.md`. Changes made: each `theorem
… := sorry` became a Batteries `theorem_wanted`, renamed to the unqualified name shown and
placed in namespace `MathlibExt.QuantumInformation.NielsenChuang.Chapter12Wanted` (the source
namespace is opened instead of entered); each statement keeps its source context in its own
section; `import`s are replaced by `public import Mathlib`. Mathematical statements are
unchanged except the hypothesis of
`card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow`, corrected as its docstring
explains.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.QuantumInformation.NielsenChuang.Chapter12Wanted

section
open Finset
open Finset
variable {α : Type*} [DecidableEq α]
/-- **Random-sampling error bound for the full BB84 test event** (Nielsen & Chuang, Exercise
12.27). The exponential bound `p ≤ (2 n + 1) * 2 ^ (-ε² n / 4)` holds for the full event of the
exercise — *fewer than `s` errors on the check bits `C`* **and** *more than `t` errors on the
untested rest `S \ C`*.

Here `(E \ C).card` counts errors on the untested bits `S \ C` (as `E ⊆ S`), which is the
exercise's count of more than `(δ + ε) n` errors among the remaining `n` bits.

Lean variant: the source's hypothesis `ε * n ≤ E.card - 2 * (s - 1)`, a lower bound on the total
number of errors, is replaced by the exercise's separation `s + ε * n ≤ t` between the two
thresholds (`δ n` and `(δ + ε) n`). The source's hypothesis excludes valid instances of the
exercise: with `t = s + ε * n` and `E.card = t + 1`, it forces `s ≤ 3`.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Exercise 12.27;
formalized by Axiomatic AI as
`Finset.card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow` in
`AxQM/ToMathlib/InformationTheory/RandomSamplingErrorBound.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band moderate).
-/
public theorem_wanted card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow
    {n : ℕ} (S E : Finset α)
    (s t : ℕ) (ε : ℝ) (hS : S.card = 2 * n) (hE : E ⊆ S) (hs : 1 ≤ s) (hε : 0 ≤ ε)
    (hst : (s : ℝ) + ε * n ≤ t) :
    (((S.powersetCard n).filter
        (fun C => (C ∩ E).card < s ∧ t < (E \ C).card)).card : ℝ) / ((2 * n).choose n)
      ≤ (2 * n + 1) * (2 : ℝ) ^ (-(ε ^ 2 * n) / 4)
end

end MathlibExt.QuantumInformation.NielsenChuang.Chapter12Wanted
