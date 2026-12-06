/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.SequentialObjectSpec

namespace Cslib.Distributed.Linearizability

/-- **Prefix-closed sequential specifications and total operations.** An object-wise `SeqSpec`
is prefix-closed exactly when its legal languages can be bundled as `SequentialObjectSpec`s:
every prefix of a legal finite list of completed operation, argument and result triples is
legal. Prefixes are taken at completed-operation boundaries; the legal language may be empty.
A state machine with an initial state specifies the finite lists labelling runs from that
state. An operation is total exactly when every state and argument have a result and a
successor transition; otherwise it is partial, witnessed by a state and argument with no
result or successor. Totality includes unreachable states and requires neither determinism
nor totality of other operations.

Source: M. P. Herlihy and J. M. Wing, *Linearizability: a correctness condition for concurrent
objects*, ACM Transactions on Programming Languages and Systems 12(3) (1990), 463–492, §2.1,
https://www.cs.columbia.edu/~wing/publications/HerlihyWing90.pdf. -/
public theorem_wanted sequentialSpec_prefix_closed_and_total_iff {State : Type*}
    (spec : SeqSpec) (machine : LTS State (ℕ × ℕ × ℕ)) (initial : State) (op : ℕ) :
    ((∀ o (xs ys : List (ℕ × ℕ × ℕ)), xs <+: ys → spec o ys → spec o xs) ↔
      ∃ specs : ℕ → SequentialObjectSpec ℕ ℕ ℕ,
        ∀ o xs, (specs o).legal xs ↔ spec o xs) ∧
    (∀ xs, (SequentialObjectSpec.ofMachine machine initial).legal xs ↔
      ∃ s, machine.MTr initial xs s) ∧
    (IsTotalOperation machine op ↔ ∀ s a, ∃ r t, machine.Tr s (op, a, r) t) ∧
    (¬ IsTotalOperation machine op ↔ ∃ s a, ∀ r t, ¬ machine.Tr s (op, a, r) t)

end Cslib.Distributed.Linearizability
