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

@[expose] public section

open Matrix

namespace MathlibExt.LinearAlgebra.Matrix.MajorizationWanted

universe u w

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- **Majorization is mixing of permutations** (Nielsen and Chuang, Proposition 12.11). A real
vector `x` is majorized by `y` iff `x` is a convex combination of the vectors obtained from `y` by
permuting its entries, `x = ∑_π w_π P_π y`.

Lean variant: majorization is written out as equal sums together with: every sum of `k` entries of
`x` is at most some sum of `k` entries of `y`. This is AxQM's `Majorize`, which bounds each such sum
by the largest sum of `k` entries of `y`.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Proposition 12.11;
restated from Axiomatic AI's AxQM `majorize_iff_exists_sum_perm`
(`AxQM/ToMathlib/Analysis/Convex/Majorization.lean`, Axiomatic-AI/AxQM@2ccf167, Apache-2.0). -/
public theorem_wanted majorize_iff_exists_sum_perm {x y : n → ℝ} :
    ((∑ i, x i = ∑ i, y i) ∧ ∀ s : Finset n, ∃ t : Finset n, t.card = s.card ∧
        ∑ i ∈ s, x i ≤ ∑ i ∈ t, y i) ↔
      ∃ w : Equiv.Perm n → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
        x = ∑ σ : Equiv.Perm n, w σ • (σ.permMatrix ℝ *ᵥ y)

/-- **Uhlmann's majorization theorem** (Nielsen and Chuang, Theorem 12.13). For Hermitian matrices
`H` and `K`, the eigenvalues of `H` are majorized by those of `K` iff `H` is a convex combination of
unitary conjugates of `K`, `H = ∑ⱼ pⱼ Uⱼ K Uⱼ†`.

Lean variant: majorization is written out as equal eigenvalue sums together with: every sum of `k`
eigenvalues of `H` is at most some sum of `k` eigenvalues of `K`. This is AxQM's `Majorize`, which
bounds each such sum by the largest sum of `k` eigenvalues of `K`.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 12.13; restated
from Axiomatic AI's AxQM `Matrix.IsHermitian.majorize_iff_exists_sum_smul_unitary_conj`
(`AxQM/ToMathlib/Analysis/Matrix/HermitianMajorization.lean`, Axiomatic-AI/AxQM@2ccf167,
Apache-2.0). -/
public theorem_wanted majorize_iff_exists_sum_smul_unitary_conj {𝕜 : Type w} [RCLike 𝕜]
    {H K : Matrix n n 𝕜} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ((∑ i, hH.eigenvalues i = ∑ i, hK.eigenvalues i) ∧
      ∀ s : Finset n, ∃ t : Finset n, t.card = s.card ∧
        ∑ i ∈ s, hH.eigenvalues i ≤ ∑ i ∈ t, hK.eigenvalues i) ↔
      ∃ (k : ℕ) (p : Fin k → ℝ) (U : Fin k → Matrix n n 𝕜),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, U j ∈ unitaryGroup n 𝕜) ∧
          H = ∑ j, p j • (U j * K * (U j)ᴴ)

end MathlibExt.LinearAlgebra.Matrix.MajorizationWanted
