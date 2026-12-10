/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.SelfStabilization
public import CSLibExt.Computability.Distributed.TokenRing
public import CSLibExt.Computability.Distributed.TokenRingConvergence
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

namespace Cslib.Distributed.TokenRing

/-- On a ring of `m + 1` machines, configurations assign one counter modulo `K` to each machine
(an integer counter when `K = 0`). There is a single transition label. A transition from `x` to
`y` exists exactly when one privileged machine makes its prescribed move in `x` and all other
machines keep their values. -/
def central_daemon_lts (m K : ℕ) : Cslib.LTS (ZMod (m + 1) → ZMod K) Unit where
  Tr := fun x _ y ↦ Step x y

/-- **Sharp central-daemon threshold for Dijkstra's token ring.** There are `m + 1 ≥ 2`
machines and `K ≥ 2` counter states. Every configuration has an outgoing step. With every
infinite execution admitted, closure, coverage and convergence to `Legit` hold exactly when
`m ≤ K`, or `K ≥ n - 1` for the actual machine count `n = m + 1`. In particular, for `m ≥ 2`
the boundary `K = m` stabilizes. Below the threshold there is a positive-period execution
consisting entirely of illegitimate configurations. From a legitimate configuration, the
unique privileged machine advances by one ring position at each step.

Sources: W. Fokkink, J.-H. Hoepman and J. Pang, *A Note on K-State Self-Stabilization in a
Ring with K = N*, Nordic Journal of Computing (2005), Theorem 1 and §4; E. W. Dijkstra,
*Self-stabilizing Systems in Spite of Distributed Control*, CACM (1974), and
*Self-stabilization in Spite of Distributed Control*, EWD391 (1973), p. 5. -/
theorem_wanted self_stabilizing_iff_state_count_and_token_circulation
    (m K : ℕ) (hm : 1 ≤ m) (hK : 2 ≤ K) :
    (∀ x : ZMod (m + 1) → ZMod K, ∃ y, Step x y) ∧
    ((central_daemon_lts m K).SelfStabilizing Legit (fun _ _ ↦ True) ↔ m ≤ K) ∧
    (K < m → ∃ (ss : ℕ → (ZMod (m + 1) → ZMod K)) (p : ℕ),
      0 < p ∧ Function.Periodic ss p ∧
      (central_daemon_lts m K).OmegaExecution ss (Cslib.ωSequence.const ()) ∧
      ∀ t, ¬ Legit (ss t)) ∧
    (∀ ss : ℕ → (ZMod (m + 1) → ZMod K),
      (central_daemon_lts m K).OmegaExecution ss (Cslib.ωSequence.const ()) → Legit (ss 0) →
      ∃ i : ZMod (m + 1), ∀ (t : ℕ) (j : ZMod (m + 1)),
        privileged (ss t) j ↔ j = i + (t : ZMod (m + 1)))

end Cslib.Distributed.TokenRing
