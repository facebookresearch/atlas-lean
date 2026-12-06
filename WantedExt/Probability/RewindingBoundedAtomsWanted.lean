/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Rewinding
public import Mathlib.Analysis.Real.Sqrt

public section

namespace WantedExt.Probability.RewindingBoundedAtoms

open Cslib.Crypto.Framework

/-- **Rewinding lemma for challenge laws with bounded atoms.** The first stage samples a
shared state from `X`, the challenge has the state-dependent law `C s`, and the second stage
samples an answer from `answer s t`. A run succeeds when `ok s t a` is true. If every atom of
`C s` has mass at most `κ` for each state, the one-run success probability `ε` and the probability
`δ` of two successful runs with distinct challenges satisfy `ε ^ 2 - κ * ε ≤ δ` and
`ε ≤ κ + Real.sqrt δ`. The two runs are independent conditional on the shared state; each
samples its own challenge and a fresh answer conditional on that challenge.

For uniform challenges, `κ = 1 / Fintype.card T` gives `ε ^ 2 - ε / Fintype.card T ≤ δ`.
The atom bound is conditional on each state; a bound on the unconditional challenge law does
not suffice. As in the discrete framework, the state and answer laws are arbitrary `PMF`s;
only the challenge type is required to be finite.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
§19.1, Lemma 19.2 and Exercise 19.5(a), extended to state-dependent challenge laws by the
bounded-atom conditioning argument. The uniform deterministic case is
`Cslib.Crypto.Framework.sq_sub_div_card_le_winProb_rewind`. -/
theorem_wanted sq_sub_mul_le_winProb_rewind {S T A : Type*} [Fintype T] [DecidableEq T]
    (X : PMF S) (C : S → PMF T) (answer : S → T → PMF A) (ok : S → T → A → Bool)
    (κ : ℝ) (hκ : ∀ s t, (C s t).toReal ≤ κ) :
    let ε := winProb (X.bind fun s => (C s).bind fun t => (answer s t).map (ok s t))
    let δ := winProb (X.bind fun s => (C s).bind fun t => (C s).bind fun t' =>
      (answer s t).bind fun a => (answer s t').map fun a' =>
        ok s t a && ok s t' a' && decide (t ≠ t'))
    ε ^ 2 - κ * ε ≤ δ ∧ ε ≤ κ + Real.sqrt δ

end WantedExt.Probability.RewindingBoundedAtoms
