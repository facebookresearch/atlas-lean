/-
# Nielsen and Chuang, Chapter 11: entropy and convexity statements from AxQM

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
the file LICENSE. Authors: Winston Yin, Frank Koppens." File:
`AxQM/ToMathlib/Analysis/InnerProductSpace/GeneralizedKleinInequality.lean`. (The statement taken
from `AxQM/ToMathlib/Analysis/InnerProductSpace/DepolarizingTwirl.lean`, for Exercise 11.19, is
proved in `MathlibExt/Analysis/InnerProductSpace/DepolarizingTwirl.lean`.) AxQM's NOTICE file
states that each task is a Lean 4 statement of a result or exercise from *Quantum Computation
and Quantum Information* by Michael A. Nielsen and Isaac L. Chuang (Cambridge University Press),
cited by item number, that the book is not reproduced and no passage of it is quoted, and that
rights in the book remain with its rights holders; the attribution notices of that NOTICE file
that pertain to this file are reproduced in `WantedExt/Sources/AxQM.md`. Changes made: each
`theorem … := sorry` became a Batteries `theorem_wanted`, renamed to the unqualified name shown
and placed in namespace `MathlibExt.QuantumInformation.NielsenChuang.Chapter11Wanted` (the
source namespace is opened instead of entered); each statement keeps its source context in its
own section; `import`s are replaced by `public import Mathlib`; the docstring of
`generalized_klein_inequality` states the statement's hypotheses, gives the book's hypothesis on
`f`, no longer says that the inequality is written in the book's notation, and ends with a
`Source:` paragraph. Mathematical statements are unchanged.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.Analysis.InnerProductSpace.DepolarizingTwirl

@[expose] public section

namespace MathlibExt.QuantumInformation.NielsenChuang.Chapter11Wanted

section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E]
/-- **Generalized Klein's inequality** (Nielsen–Chuang, Problem 11.1). Let `A` and `B` be
self-adjoint operators on a finite-dimensional complex inner product space `E`, let `f : ℝ → ℝ`
be convex on a convex set `S ⊆ ℝ` that contains the spectra of `A` and `B`, and let
`f' : ℝ → ℝ` be such that `f` has derivative `f' b` at each point `b` of the spectrum of `B`.
Then

`re tr((cfc f' B) ∘ (A - B)) ≤ re tr(cfc f A) - re tr(cfc f B)`,

i.e. `tr(f(A) - f(B)) ≥ tr((A - B) f'(B))`, where `cfc f A` is `f(A)`, the function `f` applied
to `A` by the continuous functional calculus, and `tr` is the trace of linear maps of `E`.

Nielsen and Chuang pose the problem for a convex function `f` from the real numbers to the real
numbers, which induces a function on Hermitian operators as described in their Section 2.1.8.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
University Press, 2000, Problem 11.1, p. 525; formalized by Axiomatic AI as
`generalized_klein_inequality` in
`AxQM/ToMathlib/Analysis/InnerProductSpace/GeneralizedKleinInequality.lean` (Axiomatic-AI/AxQM,
branch `independent`, 2ccf167).
-/
public theorem_wanted generalized_klein_inequality
    {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {S : Set ℝ} {f f' : ℝ → ℝ} (hf : ConvexOn ℝ S f)
    (hAS : spectrum ℝ A ⊆ S) (hBS : spectrum ℝ B ⊆ S)
    (hderiv : ∀ b ∈ spectrum ℝ B, HasDerivAt f (f' b) b) :
    RCLike.re (LinearMap.trace ℂ E ((cfc f' B).toLinearMap ∘ₗ (A - B).toLinearMap)) ≤
      RCLike.re (LinearMap.trace ℂ E (cfc f A).toLinearMap) -
        RCLike.re (LinearMap.trace ℂ E (cfc f B).toLinearMap)
end

end MathlibExt.QuantumInformation.NielsenChuang.Chapter11Wanted
