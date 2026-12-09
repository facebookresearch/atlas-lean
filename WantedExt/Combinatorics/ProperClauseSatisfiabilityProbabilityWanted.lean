/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Combinatorics.RandomKSat

/-! # The support-then-signs law of a random proper-clause formula -/

@[expose] public section

namespace MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted

open scoped BigOperators
open Cslib.Combinatorics.RandomKSat

open Classical in
/-- For natural numbers `n, k, m` and an event on ordered `m`-tuples of proper `k`-clauses on
`n` variables, the counting probability of the event: the number of formulas in it divided by
the number of all such formulas, with totalized division (`x / 0 = 0`). -/
noncomputable def formulaProbability (n k m : ℕ) (event : Formula n k m → Prop) : ℝ :=
  (Fintype.card { F : Formula n k m // event F } : ℝ) / (Fintype.card (Formula n k m) : ℝ)

open Classical in
/-- **Support-then-signs law of a random proper-clause formula.** If `k ≤ n`, then for every
event on ordered `m`-tuples of proper `k`-clauses on `n` variables, its counting probability is
the sum, over the `m`-tuples of signed supports whose clauses, decoded by `clauseEquiv n k`, form
a formula in the event, of the product over the `m` clauses of `1 / C(n, k)` for the support and
`1 / 2` for each of its signs.

Source: OpenAI, [FixedClauseThreshold.lean, lines 5–8](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FixedClauseThreshold.lean#L5-L8):
proper clauses choose distinct variables uniformly with independent fair signs, and formulas
are independent uniform clause draws with replacement. -/
theorem_wanted formulaProbability_eq_support_sign_product (n k m : ℕ) (hk : k ≤ n)
    (event : Formula n k m → Prop) :
    formulaProbability n k m event =
      ∑ F : Fin m → (Σ s : {s : Finset (Fin n) // s.card = k}, ↥s.val → Bool),
        if event (fun j => (clauseEquiv n k).symm (F j)) then
          ∏ j : Fin m, ((1 / (n.choose k : ℝ)) * ∏ _i : (F j).1.val, (1 / 2 : ℝ))
        else 0

end MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted
