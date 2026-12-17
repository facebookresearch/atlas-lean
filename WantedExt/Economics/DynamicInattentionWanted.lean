/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Preference.DynamicInattentionLogit

/-!
# Dynamic rational inattention and optimal default rules

The optimality conclusion allows discount factors of zero. The on-path equality of action
laws needs a strictly positive effective discount at the period in question.
-/

@[expose] public section

namespace DynamicInattention.Model

variable {A Y : Type*} {Θ : ℕ → Type*}
  [Fintype A] [Fintype Y] [∀ t, Fintype (Θ t)]

/-- **Dynamic inattention and biased dynamic logit.** At an optimal default, the dynamic
logit rule for `u + log q` solves the reduced inattention problem. The default agrees with
its induced conditional action law at every reached node with positive effective discount.
In particular, if the one-period discounts are all positive, agreement holds at every
reached node.

The paper allows a zero one-period discount. A node reached after a zero discount receives
no weight in the initial objective, so the log-score argument does not force agreement there.
For example, take one state and one signal, two actions, discount factors `1,0,0,…`, equal
first-period payoffs, and second-period payoffs `0,1`. A uniform default is optimal, but
at the reached second-period nodes the logit action masses are proportional to `1,e`.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, Theorem 1 and Eq. (5), pp. 12–13)][steiner2017inattention].
The positive-effective-discount restriction in Eq. (5) is derived here, since §2 allows
zero discounts (p. 8) and the strict log-score comparison is weighted by the effective
discount (§3.3, Eq. (14) and properness, pp. 18–19; proof of Theorem 1, p. 34). -/
theorem_wanted optimalDefault_yields_dynamicInattention (M : Model A Y Θ)
    (q : DefaultRule A Y) (V : Continuation A Y Θ) (p : ChoiceRule A Y Θ)
    (hq : M.IsOptimalDefault q V) (hp : M.IsDynamicLogit (M.biasedPayoff q) V p) :
    M.SolvesInattention p ∧ M.AgreesAtDiscountedReachedNodes p q ∧
      ((∀ t, 0 < M.discount t) → M.AgreesAtReachedNodes p q)

end DynamicInattention.Model
