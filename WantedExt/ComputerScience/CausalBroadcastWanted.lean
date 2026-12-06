/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.VectorTimestampBroadcast

@[expose] public section

namespace Cslib.Distributed.VectorTimestampBroadcast

open ReliableBroadcast

/-- **Correctness of causal broadcast with vector timestamps.** Consider an asynchronous
crash-failure execution of the vector-timestamp wrapper over reliable broadcast. The hypothesis
`Legal` specifies initially zero vectors, prompt self-delivery on broadcast with the vector
stamped before its increment, ignoring self echoes, and remote delivery only by removing a
pending packet whose timestamp is dominated in every coordinate. Each delivery increments
exactly the coordinate of its sender. Processes take no actions after crashing.

The vectors count application deliveries. A sender's zero-based serial equals both its self-count at
broadcast and the number of strictly earlier sends by that sender. Its timestamp is its entire
pre-increment vector, and its sender coordinate equals that serial: the one-based `k`-th
broadcast carries sender coordinate `k - 1`. Every receiver has delivered the whole sender prefix
below its count, and the next delivered serial equals that count. Every application delivery,
also at a process that later crashes, follows all causal predecessors. Causality is the
transitive closure of earlier broadcasts or application deliveries at the subsequent sender.
Every correct sender's broadcast is eventually delivered at every correct process, and the
application events satisfy reliable-broadcast validity, ordinary agreement and uniform integrity.
`Transport` includes eventual self-receipt for a correct broadcaster through validity; agreement
then ensures receipt at every correct process, supplying correct-broadcaster termination.

`FairInspection` makes explicit the scheduling assumption in the pending-set loop: correct
processes revisit persistently pending candidates. It assumes no successful delivery.
Application broadcast and prompt self-delivery use adjacent microsteps so integrity is strict.
No finite-population or nonempty-correct-set assumption is needed for this trace formulation.

Sources: A. Bieniusa, *Fault-tolerance in message-passing distributed systems: broadcast*,
Programming Distributed Systems, TU Kaiserslautern, 2020, slides 41 and 47,
https://pl.cs.uni-kl.de/homepage/teaching/ss20/progdist/slides/5_broadcast.pdf;
M. Raynal, A. Schiper and S. Toueg, *The causal ordering abstraction and a simple way to
implement it*, Information Processing Letters 39(6):343–350, 1991;
K. Birman, A. Schiper and P. Stephenson, *Lightweight causal and atomic group multicast*,
ACM Transactions on Computer Systems 9(3):272–314, 1991. -/
theorem_wanted vectorTimestamp_causalBroadcast_correctness {P D : Type*} [DecidableEq P]
    (a : Trace P D) (hlegal : Legal a) (htransport : Transport a)
    (hfair : FairInspection a) :
    (∀ (p r : P) (t : ℕ), clock a p r t =
      (List.range t).countP (fun i => decide ((a i).component = some (p, r)))) ∧
    (∀ (i : ℕ) (w : Packet P D), a i = .send w →
      w.1.seq = clock a w.1.sender w.1.sender i ∧
      w.2 = (fun r => clock a w.1.sender r i) ∧
      w.1.seq = (List.range i).countP (fun j => match a j with
        | .send v => decide (v.1.sender = w.1.sender)
        | _ => false) ∧
      w.2 w.1.sender = w.1.seq) ∧
    (∀ (t : ℕ) (p r : P) (k : ℕ), k < clock a p r t →
      ∃ i < t, ∃ w : Packet P D,
        (a i).output = some (p, w) ∧ w.1.sender = r ∧ w.1.seq = k) ∧
    (∀ (t : ℕ) (p : P) (w : Packet P D), (a t).output = some (p, w) →
      w.1.seq = clock a p w.1.sender t) ∧
    (∀ (p : P) (x y : Message P D) (t : ℕ),
      Precedes a x y → application a t = some (.deliver p y) →
      ∃ u < t, application a u = some (.deliver p x)) ∧
    (∀ (p : P), p ∈ correct a → ∀ (m : Message P D) (t : ℕ),
      application a t = some (.broadcast p m) → ∀ (q : P), q ∈ correct a →
      ∃ u > t, application a u = some (.deliver q m)) ∧
    IsReliableBroadcast Diffusion.Message.sender (correct a) (application a)

end Cslib.Distributed.VectorTimestampBroadcast
