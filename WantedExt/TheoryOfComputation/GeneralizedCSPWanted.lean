/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.CSP.Payoff

public section

namespace Cslib.Complexity.CSP

open scoped BigOperators

open Classical in
/-- **Generalized CSPs with payoff functions.** For a fixed finite family of `k`-ary payoffs
on `Fin q` valued in `[0,1]`, an instance is a probability distribution over payoff indices
and ordered variable scopes. Each assignment's expected payoff is the corresponding weighted
sum, and the optimum is its attained maximum over assignments. Max-`P` is the indicator-payoff
special case with arbitrary coordinatewise cyclic shifts: its constraint law is unchanged
and its value is the probability mass of satisfied shifted constraints.

We require the standard finite-instance setting and a nonempty alphabet (`q > 0`), so the
assignment space is finite and nonempty. Scopes may repeat variables, and the joint law of
shifts and scopes is unrestricted.

Sources: Prasad Raghavendra, "Optimal Algorithms and Inapproximability Results for Every
CSP?", STOC 2008, §3.1, Definitions 3.1–3.2; Prasad Raghavendra and David Steurer, "How to
Round Any CSP", FOCS 2009, §1. The cyclic-shift convention for literals is also described in
Per Austrin and Elchanan Mossel, "Approximation Resistant Predicates From Pairwise
Independence", CCC 2008, §1. -/
public theorem_wanted generalized_csp_spec (q k : ℕ) (V Λ : Type*)
    [NeZero q] [Fintype V] [Fintype Λ]
    (payoff : Λ → (Fin k → Fin q) → Set.Icc (0 : ℝ) 1) :
    (∀ I : PayoffInstance V payoff,
      (∀ x : V → Fin q,
        I.value x = ∑ c, (I.constraints c).toReal * (payoff c.1 (x ∘ c.2)).val) ∧
      IsGreatest (Set.range I.value) I.optimum) ∧
    (∀ (P : Set (Fin k → Fin q)) (w : PMF ((Fin k → Fin q) × (Fin k → V))),
      (PayoffInstance.ofMaxP P w).constraints = w ∧
      ∀ x : V → Fin q,
        (PayoffInstance.ofMaxP P w).value x =
          ∑ c with (fun j => x (c.2 j) + c.1 j) ∈ P, (w c).toReal)

end Cslib.Complexity.CSP
