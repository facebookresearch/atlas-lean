/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.DijkstraScholten

/-!
# Dijkstra–Scholten termination detection

Basic messages use the directed computation network; acknowledgements may use its reverse
edges. Batched delivery engages a disengaged nonroot process through one of the batch's basic
messages. Passivity and disengagement are distinct: a passive process can still owe its parent
an acknowledgement while waiting for its own deficit to vanish.
-/

@[expose] public section

namespace Cslib.Distributed.AsyncMessagePassing.DijkstraScholten

open scoped BigOperators

/-- **Termination detection guarantee of the Dijkstra–Scholten overlay.** In a finite network
with a designated root, initially only the root is active, and a passive process cannot become
active or send a basic message without receiving one. The overlay retains the acknowledgement
of the engaging message, immediately acknowledges non-engaging messages, and detaches when
passive with zero outgoing deficit. Reachable configurations satisfy exact deficit accounting
and the rooted parent-tree invariant; the root's passive, zero-deficit test implies global
quiescence. In every reliable, fairly scheduled execution (`Protocol.IsAdmissible`), once the
underlying computation is passive and sends no more basic messages, the overlay eventually
drains: all deficits and parent obligations vanish, all channels empty, and the root detects
termination permanently. Finiteness, root-only initiation, reliable delivery, and fair local
steps are the standard diffusing-computation hypotheses; reverse communication edges carry
acknowledgements. Quiescence here includes both basic and acknowledgement messages.

E. W. Dijkstra and C. S. Scholten, “Termination Detection for Diffusing Computations”,
Information Processing Letters (1980); F. Mattern, “Algorithms for Distributed Termination
Detection”, Distributed Computing (1987). -/
theorem_wanted terminationDetection_guarantee
    {P Q M : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    {G : Digraph P} (π : Protocol G Q M) (active : Q → Prop) (root : P)
    (hinit : ∀ i q, q ∈ π.init i → (active q ↔ i = root))
    (hdiffusing : ∀ i q, ¬active q →
      ¬active (π.trans i q 0).1 ∧ (π.trans i q 0).2 = 0) :
    (∀ C₀ es C Cs, (overlay π active root).IsExecution C₀ es C Cs →
      Accounting C ∧ ParentTree G active root C ∧
      (∀ e D, (overlay π active root).lts.Tr C e D →
        (overlay π active root).trans e.proc (C.state e.proc) e.delivered =
          step π active root e.proc (C.state e.proc) e.delivered) ∧
      (Detected active root C → Quiescent active C)) ∧
    ∀ Cs es, (overlay π active root).IsAdmissible Cs es →
      ∀ N, Stopped π active Cs es N → ∃ K, N ≤ K ∧ ∀ n, K ≤ n →
        Detected active root (Cs n) ∧ Quiescent active (Cs n) ∧
        ∀ i, ((Cs n).state i).deficit = 0 ∧ ((Cs n).state i).parent = none

end Cslib.Distributed.AsyncMessagePassing.DijkstraScholten
