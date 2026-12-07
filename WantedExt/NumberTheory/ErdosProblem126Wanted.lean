/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdos Problem #126: prime factors of pairwise sums
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem126Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-126`), CC BY 4.0. -/

namespace EP126

/-!
# Clause inventory for [EP-126] Erdős Problem #126

- Domain: `A ⊆ positive ℕ`, as `A : Finset ℕ` with `∀ a ∈ A, 0 < a`
  (the source requires `1 ≤ a₁ < ⋯ < aₙ`; `0` is excluded).
- Cardinality side condition: `A.card = n`.
- Ordered distinct-pair product: `∏_{a ≠ b ∈ A} (a + b)` via nested
  `Finset.prod` over `A.filter (· ≠ a)`.
- Count of distinct prime factors of that product via `Nat.primeFactors`.
- `f(n)` maximal such that every such `A` has at least `f(n)` distinct
  prime factors, as the infimum over all such `A`.
- Asymptotic question: `f(n) / log n → ∞` as `n → ∞`.
-/

/-- Number of distinct prime factors of `∏_{a ≠ b ∈ A} (a + b)`. [EP-126] -/
def distinctPrimeFactorCount (A : Finset ℕ) : ℕ :=
  (A.prod (fun a => ((A.filter (fun b => b ≠ a)).prod (fun b => a + b)))).primeFactors.card

/-- Maximal `f(n)` such that every `A ⊆ positive ℕ` with `|A| = n` has at
least `f(n)` distinct prime factors in `∏_{a ≠ b ∈ A} (a + b)`. [EP-126] -/
noncomputable def erdosF (n : ℕ) : ℕ :=
  sInf { m | ∃ A : Finset ℕ, A.card = n ∧ (∀ a ∈ A, 0 < a) ∧
    distinctPrimeFactorCount A = m }

/-- The question of Erdős Problem #126: does `f(n) / log n → ∞`? [EP-126] -/
noncomputable def GrowthQuestion : Prop :=
  Filter.Tendsto (fun n : ℕ => ((erdosF n : ℝ) / Real.log (n : ℝ))) Filter.atTop Filter.atTop

end EP126
/--
Claimed to hold (unrefereed): erdosproblems.com/126 records a claimed proof that f(n) >> n^{1/2} (AI-assisted
proof claim), and upstream FormalConjectures marks erdos_126 solved with a public sorry-free
Lean proof (fetched, not compiled). Upstream allows 0 in A, so its infimum is over a larger
family. Our positive-only erdosF (ordered pairs a != b, distinct prime factors) is therefore >=
upstream's f, and upstream's Tendsto to infinity implies ours. The evidence is a
registry-accepted proof claim plus formal proof, not a refereed paper. This records external
mathematics; no external Lean proof was replayed or imported by this migration. Source: Erdos
Problems #126, https://www.erdosproblems.com/126; Erdos Problems #126 proof claims,
https://www.erdosproblems.com/forum/thread/126/proof-claims; Lean proof of formal-conjectures
erdos_126,
https://github.com/tadamcz/erdos126/blob/2516785fe6bbc43e979cf6029c976d9f998a7fba/Erdos126/Resolutions/Erdos126_132usd_25h.lean;
formal-conjectures erdos_126,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/126.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem126`.
-/
public theorem_wanted GrowthQuestion_holds : EP126.GrowthQuestion

end MathlibExt.NumberTheory.ErdosProblem126Wanted
