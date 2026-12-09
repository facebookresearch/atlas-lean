/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 283
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem283Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-283`), CC BY 4.0. -/
/-- For every integer polynomial `p` with positive leading coefficient such that no integer `d ≥ 2`
divides `p n` for every `n ≥ 1`, every sufficiently large integer `m` equals `∑ n ∈ s, p n` for
some finite set `s` of positive integers with `∑ n ∈ s, 1 / n = 1`. -/
def conjecture : Prop :=
  ∀ (p : Polynomial ℤ),
    0 < p.leadingCoeff →
    (¬ ∃ d : ℤ, 2 ≤ d ∧ ∀ n : ℤ, 1 ≤ n → d ∣ p.eval n) →
    ∃ M : ℤ, ∀ m : ℤ, M ≤ m →
      ∃ s : Finset ℕ, (∀ n ∈ s, 0 < n) ∧
        ((∑ n ∈ s, (1 : ℚ) / (↑n : ℚ) = 1) ∧
         (∑ n ∈ s, p.eval (n : ℤ) = m))

-- Carried source audit `UM-00002030-Q001` (see the Moved/ record).

/--
Claimed to hold (unrefereed): The site records that GPT-5.5 Pro (prompted by Price) proved the answer is yes,
even with 1 replaced by any positive rational, and the database status is 'proved (Lean)'
(2026-05-10). The metadata cites an audited public Lean proof. The Lean statement matches the
source; it restricts to integer-coefficient polynomials, which is at most narrower than the
source's 'p : Z -> Z polynomial', so the resolution covers it. This records external
mathematics; no external Lean proof was replayed or imported by this migration. Source: T. F.
Bloom, Erdos Problem #283 (accessed 26 Nov 2026), https://www.erdosproblems.com/283; Lean proof
of Erdos Problem 283 (already cited in metadata),
https://github.com/Shashi456/erdos-formalizations/blob/286f856aa3fc08957b80950fd18a45aab8d045ea/Erdos/P283/Proof_flat.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem283`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.ErdosProblem283Wanted
