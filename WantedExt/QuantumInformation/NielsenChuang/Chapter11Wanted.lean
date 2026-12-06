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
own section; `import`s are replaced by `public import Mathlib`. `generalized_klein_inequality`
takes the section's `[FiniteDimensional ℂ E] [CompleteSpace E]` as binders, so that its statement
assumes finite dimension, as AxQM's `theorem` does, and its docstring is restated to give its
hypotheses. This restores AxQM's own statement.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.Analysis.InnerProductSpace.DepolarizingTwirl

@[expose] public section

namespace MathlibExt.QuantumInformation.NielsenChuang.Chapter11Wanted

section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
/-- **Generalized Klein's inequality.** Let $E$ be a finite-dimensional complex inner product
space, $A$ and $B$ self-adjoint operators on $E$, $S \subseteq \mathbb R$ a convex set that
contains the spectra of $A$ and $B$, and $f, f' : \mathbb R \to \mathbb R$ such that $f$ is convex
on $S$ and has derivative $f'(b)$ at every point $b$ of the spectrum of $B$. Then
$$\operatorname{Re}\operatorname{tr}\bigl(f'(B)(A-B)\bigr)
  \le \operatorname{Re}\operatorname{tr} f(A) - \operatorname{Re}\operatorname{tr} f(B),$$
where $f(A) = \sum_\lambda f(\lambda) P_\lambda$ for the spectral decomposition
$A = \sum_\lambda \lambda P_\lambda$, and likewise for $f(B)$ and $f'(B)$.

Nielsen and Chuang pose the problem for a convex function $f$ from the real numbers to the real
numbers; convexity of $f$ only on $S$, the derivative $f'$ only on the spectrum of $B$, and the
real parts of the traces are this statement's form.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
University Press, 2000, Problem 11.1, inequality (11.130) (p. 525 by the book's index);
formalized by Axiomatic AI as `generalized_klein_inequality` in
`AxQM/ToMathlib/Analysis/InnerProductSpace/GeneralizedKleinInequality.lean` (Axiomatic-AI/AxQM,
branch `independent`, 2ccf167).
-/
public theorem_wanted generalized_klein_inequality [FiniteDimensional ℂ E] [CompleteSpace E]
    {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {S : Set ℝ} {f f' : ℝ → ℝ} (hf : ConvexOn ℝ S f)
    (hAS : spectrum ℝ A ⊆ S) (hBS : spectrum ℝ B ⊆ S)
    (hderiv : ∀ b ∈ spectrum ℝ B, HasDerivAt f (f' b) b) :
    RCLike.re (LinearMap.trace ℂ E ((cfc f' B).toLinearMap ∘ₗ (A - B).toLinearMap)) ≤
      RCLike.re (LinearMap.trace ℂ E (cfc f A).toLinearMap) -
        RCLike.re (LinearMap.trace ℂ E (cfc f B).toLinearMap)
end

end MathlibExt.QuantumInformation.NielsenChuang.Chapter11Wanted
