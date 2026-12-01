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
the file LICENSE. Authors: Winston Yin, Frank Koppens." Files:
`AxQM/ToMathlib/Analysis/InnerProductSpace/DepolarizingTwirl.lean`,
`AxQM/ToMathlib/Analysis/InnerProductSpace/GeneralizedKleinInequality.lean`. AxQM's NOTICE file
states that each task is a Lean 4 statement of a result or exercise from *Quantum Computation
and Quantum Information* by Michael A. Nielsen and Isaac L. Chuang (Cambridge University Press),
cited by item number, that the book is not reproduced and no passage of it is quoted, and that
rights in the book remain with its rights holders; the attribution notices of that NOTICE file
that pertain to this file are reproduced in `WantedExt/Sources/AxQM.md`. Changes made: each
`theorem … := sorry` became a Batteries `theorem_wanted`, renamed to the unqualified name shown
and placed in namespace `MathlibExt.QuantumInformation.NielsenChuang.Chapter11Wanted` (the
source namespace is opened instead of entered); each statement keeps its source context in its
own section; `import`s are replaced by `public import Mathlib`. Mathematical statements are
unchanged.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.QuantumInformation.NielsenChuang.Chapter11Wanted

section
open Module InnerProductSpace ContinuousLinearMap
open LinearIsometryEquiv
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E]
/-- **There is a finite unitary `1`-design realising the completely depolarizing channel**
(Nielsen & Chuang, Exercise 11.19, existential form). On any nontrivial finite-dimensional inner
product space of dimension `d = finrank 𝕜 E`, there exist a finite family of unitaries
`Uⱼ : E ≃ₗᵢ[𝕜] E` and a probability distribution `pⱼ` such that for **every** operator `A`,

`∑ⱼ pⱼ Uⱼ A Uⱼ† = (tr A / d) • I`.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Exercise 11.19;
formalized by Axiomatic AI as `LinearIsometryEquiv.exists_conjStarAlgEquiv_oneDesign` in
`AxQM/ToMathlib/Analysis/InnerProductSpace/DepolarizingTwirl.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band moderate).
-/
public theorem_wanted exists_conjStarAlgEquiv_oneDesign [Nontrivial E] :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → (E ≃ₗᵢ[𝕜] E)) (p : ι → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        ∀ A : E →L[𝕜] E, ∑ i, (p i : 𝕜) • (U i).conjStarAlgEquiv A
          = (LinearMap.trace 𝕜 E (A : E →ₗ[𝕜] E) / (Module.finrank 𝕜 E : 𝕜)) • (1 : E →L[𝕜] E)
end

section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E]
/-- **Generalized Klein's inequality** (Nielsen–Chuang, Problem 11.1).

`re tr((cfc f' B) ∘ (A - B)) ≤ re tr(cfc f A) - re tr(cfc f B)`,

i.e. `tr(f(A) - f(B)) ≥ tr((A - B) f'(B))` in N&C's notation.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Problem 11.1;
formalized by Axiomatic AI as `generalized_klein_inequality` in
`AxQM/ToMathlib/Analysis/InnerProductSpace/GeneralizedKleinInequality.lean` (Axiomatic-AI/AxQM,
branch `independent`, 2ccf167; difficulty band moderate).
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
