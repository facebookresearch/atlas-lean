/-
# Nielsen and Chuang, Chapter 5: number-theory statements from AxQM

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
`AxQM/ToMathlib/Analysis/Fourier/FiniteAbelian/SubgroupCharacterSum.lean`,
`AxQM/ToMathlib/NumberTheory/DiophantineApproximation/LegendreSharp.lean`,
`AxQM/ToMathlib/RingTheory/ZMod/OrderFinding.lean`. AxQM's NOTICE file states that each task is
a Lean 4 statement of a result or exercise from *Quantum Computation and Quantum Information* by
Michael A. Nielsen and Isaac L. Chuang (Cambridge University Press), cited by item number, that
the book is not reproduced and no passage of it is quoted, and that rights in the book remain
with its rights holders; the attribution notices of that NOTICE file that pertain to this file
are reproduced in `WantedExt/Sources/AxQM.md`. Changes made: each `theorem … := sorry` became a
Batteries `theorem_wanted`, renamed to the unqualified name shown and placed in namespace
`MathlibExt.QuantumInformation.NielsenChuang.Chapter5Wanted` (the source namespace is opened
instead of entered); each statement keeps its source context in its own section; `import`s are
replaced by `public import Mathlib`; the source's `DecidablePred` instance on `AddSubgroup.pi`
is declared file-locally. Mathematical statements are unchanged.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.QuantumInformation.NielsenChuang.Chapter5Wanted

/-- The decidability instance on `AddSubgroup.pi univ K` declared in AxQM's
`SubgroupCharacterSum.lean`, needed to state the character-sum identities below. -/
local instance instDecidablePredMemPiUniv {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (K : ∀ i, AddSubgroup (A i)) [∀ i, DecidablePred (· ∈ K i)] :
    DecidablePred (· ∈ AddSubgroup.pi (Set.univ : Set ι) K) := fun f =>
  decidable_of_iff (∀ i, f i ∈ K i) (by simp [AddSubgroup.mem_pi])

section
open scoped BigOperators
open AddChar
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} [∀ i, NeZero (n i)]
/-- **The (5.77) condition over `G = ∏ᵢ ℤ_{nᵢ}` holds iff it holds factorwise** (Nielsen & Chuang,
Exercise 5.26). With the standard characters `ZMod.stdAddChar (ℓᵢ · hᵢ) = e^{2πi ℓᵢ hᵢ / nᵢ}`, the
character sum over the hidden subgroup `K = ∏ᵢ K_{pᵢ}` attains its maximum `|K|` **iff each
per-factor sum attains `|K_{pᵢ}|`**.

The `DecidablePred` instance on `AddSubgroup.pi` that the source declares is declared
file-locally above.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Exercise 5.26;
formalized by Axiomatic AI as `AddChar.sum_pi_subgroup_zmod_eq_natCard_iff` in
`AxQM/ToMathlib/Analysis/Fourier/FiniteAbelian/SubgroupCharacterSum.lean` (Axiomatic-AI/AxQM,
branch `independent`, 2ccf167; difficulty band small).
-/
public theorem_wanted sum_pi_subgroup_zmod_eq_natCard_iff (K : ∀ i, AddSubgroup (ZMod (n i)))
    [∀ i, DecidablePred (· ∈ K i)] (ℓ : ∀ i, ZMod (n i)) :
    (∑ h : ↥(AddSubgroup.pi (Set.univ) K),
          ∏ i, ZMod.stdAddChar (ℓ i * (h : ∀ i, ZMod (n i)) i)
        = Fintype.card ↥(AddSubgroup.pi (Set.univ) K))
      ↔ ∀ i, ∑ h : ↥(K i), ZMod.stdAddChar (ℓ i * (h : ZMod (n i)))
          = Fintype.card ↥(K i)
end

section
open GenContFract
open Real
/-- **Sharpness of Legendre's Theorem.** The strict inequality cannot be relaxed to `≤`: it is
*not* true that every rational `q` with `|ξ - q| ≤ 1 / (2 * q.den ^ 2)` is a convergent of `ξ`.

This is *Nielsen & Chuang* Theorem 5.1 read literally, with its non-strict hypothesis `≤`; the
faithful, correct statement is the strict form.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 5.1;
formalized by Axiomatic AI as `Real.not_forall_exists_convs_eq_of_abs_sub_le` in
`AxQM/ToMathlib/NumberTheory/DiophantineApproximation/LegendreSharp.lean` (Axiomatic-AI/AxQM,
branch `independent`, 2ccf167; difficulty band small).
-/
public theorem_wanted not_forall_exists_convs_eq_of_abs_sub_le :
    ¬ ∀ (ξ : ℝ) (q : ℚ), |ξ - (q : ℝ)| ≤ 1 / (2 * (q.den : ℝ) ^ 2) →
      ∃ n, (GenContFract.of ξ).convs n = (q : ℝ)
end

section
open Finset
open ZMod
/-- **Corrected Nielsen & Chuang Theorem 5.3 (= Theorem A4.13), as a cardinality bound.**

`(2 ^ (m - 1) - 1) * φ(N) ≤ 2 ^ (m - 1) * #{good units}`.

Interpreting the uniform choice of a random unit, the probability of drawing a good unit is
`#{good}/φ(N) ≥ 1 - 1/2^{m-1}`. (Nielsen & Chuang print `1 - 1/2^m`; that bound is an erratum.)

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 5.3;
formalized by Axiomatic AI as `ZMod.orderFinding_good_units_card_ge` in
`AxQM/ToMathlib/RingTheory/ZMod/OrderFinding.lean` (Axiomatic-AI/AxQM, branch `independent`,
2ccf167; difficulty band moderate).
-/
public theorem_wanted orderFinding_good_units_card_ge
    {N : ℕ} [NeZero N] (hN : Odd N) (hN1 : 1 < N) :
    (2 ^ (N.primeFactors.card - 1) - 1) * N.totient ≤
      2 ^ (N.primeFactors.card - 1) *
        #{x : (ZMod N)ˣ | Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1}
end

end MathlibExt.QuantumInformation.NielsenChuang.Chapter5Wanted
