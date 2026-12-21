/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Fork

/-!
# The general forking lemma

The probability of a successful rerun when a randomized algorithm is restarted with a fresh
suffix of its answer tape. Unlike the lazy-oracle experiment in `Fork`, this statement permits
an arbitrary algorithm on the input, coins and tape and imposes no fresh-query condition.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

open Cslib.Probability.PMF

/-- **The general forking lemma.** Let `q` be positive and let the finite answer alphabet `H`
have at least two elements. Draw an input from `input`, uniform coins from the finite nonempty
coin space `R`, and an independent uniform `q`-entry tape. The algorithm `A` returns `none` for
failure (index zero in the source) or `some (j, σ)` for success at the zero-based position `j`.

Let `acc` be the probability of success. In the fork, keep the input, coins and tape entries
strictly before `j` and take the entries from `j` onward from a second independent uniform tape.
The fork succeeds when the first and second runs return the same successful index and their
answers at that index differ. If `frk` is the probability of this event, then
`acc * (acc / q - 1 / |H|) ≤ frk`.

The size hypotheses are kept from the source. The bound is trivial for `q = 0`, when no
run can succeed, or for a singleton `H`, when the lower bound is nonpositive.

Source: M. Bellare and G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General
Forking Lemma*, ACM CCS 2006, Lemma 1, inequality (1). -/
theorem_wanted general_forking_lemma {X R H S : Type*} [Fintype R] [Nonempty R]
    [Fintype H] [Nonempty H] [DecidableEq H] {q : ℕ} (_hq : 0 < q)
    (_hH : 2 ≤ Fintype.card H) (input : PMF X)
    (A : X → R → (Fin q → H) → Option (Fin q × S)) :
    let tape := uniformOfFintype (Fin q → H)
    let acc := winProb (input.bind fun x => (uniformOfFintype R).bind fun ρ =>
      tape.map fun t => (A x ρ t).isSome)
    let frk := winProb (input.bind fun x => (uniformOfFintype R).bind fun ρ =>
      tape.bind fun t => tape.map fun t' =>
        match (A x ρ t).map Prod.fst with
        | none => false
        | some j =>
          decide ((A x ρ (forkTape j t t')).map Prod.fst = some j ∧ t j ≠ t' j))
    acc * (acc / q - 1 / Fintype.card H) ≤ frk

end Cslib.Crypto.Framework
