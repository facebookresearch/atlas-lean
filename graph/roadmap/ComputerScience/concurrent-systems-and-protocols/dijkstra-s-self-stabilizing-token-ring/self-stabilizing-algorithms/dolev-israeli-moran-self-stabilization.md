# Dolev–Israeli–Moran self-stabilizing mutual exclusion and spanning trees with read/write atomicity

Assuming only that single reads and single writes of shared registers are atomic, and a distinguished root processor, there are self-stabilizing protocols for mutual exclusion on trees and for spanning-tree construction on connected systems under a fair scheduler, and their fair composition gives self-stabilizing mutual exclusion on general networks.

**Theorem (Dolev, Israeli and Moran, 1993).** Consider a distributed system of processors that communicate with their neighbours in a connected communication graph through shared registers, where the only atomic operations are a single read or a single write of one register (local computation being a separate step), and which may start in an arbitrary state. One processor is distinguished as the root; the other processors are identical and anonymous. The scheduler is fair: in every infinite execution every processor takes infinitely many steps. Self-stabilization means that from every configuration every fair execution reaches a legitimate configuration, after which all configurations are legitimate; for mutual exclusion, legitimacy means that at most one processor is in its critical section in every configuration, and in every fair execution every processor enters its critical section infinitely often. Then:

1. there is a self-stabilizing mutual exclusion protocol for systems whose communication graph is a tree rooted at the distinguished processor;
2. there is a self-stabilizing protocol that constructs a breadth-first spanning tree rooted at the distinguished processor for systems with any connected communication graph;
3. combining the two by fair protocol composition yields a self-stabilizing mutual exclusion protocol for systems with a general connected communication graph. In the composition, the spanning-tree protocol of item 2 writes the tree variables (distances and parent pointers) and does not read the variables of the mutual exclusion protocol; the mutual exclusion protocol of item 1 runs on the tree given by the parent pointers and only reads the tree variables, never writing them. Every processor alternates between steps of the two protocols, so in every fair execution of the composition each processor takes infinitely many steps of each protocol. The spanning-tree layer therefore stabilizes as on its own, after which the tree variables are constant, and the mutual exclusion layer then stabilizes as on that fixed tree; the set of configurations that are legitimate for both layers is closed under all steps.

For dynamic systems the protocols stabilize after the last topology change: if the topology changes only finitely often and the final graph is connected and contains the root, every fair execution from the configuration after the last change reaches a legitimate configuration. No guarantee is claimed while changes continue.

## Expansion

Under read/write atomicity a processor acts on values read in separate atomic steps, which may already be outdated when it writes, so the protocols must tolerate stale reads. The root breaks symmetry: without it, an anonymous symmetric network under a symmetry-preserving fair schedule could stay in symmetric configurations forever, and an unfair scheduler could keep some processor out of its critical section forever. The spanning-tree protocol lets each processor repeatedly set its distance to the minimum of its neighbours' distances plus one (the root keeping $0$) and choose a parent attaining it; after the distances stabilize the parent pointers form a breadth-first tree. Fair composition runs the spanning-tree protocol and the mutual exclusion protocol together; once the spanning-tree layer has stabilized, the variables read by the mutual exclusion layer no longer change, and the mutual exclusion layer, which circulates a token along an Euler tour of the tree, then stabilizes as it would on a fixed tree.

Key unstated prerequisites needed before this node is ready for formalization:

- The read/write atomicity model with a distinguished root and a fair scheduler.
- Self-stabilizing mutual exclusion on a rooted tree and its legitimacy predicate with liveness.
- Self-stabilizing breadth-first spanning tree construction by distance minimization.
- Fair composition of self-stabilizing protocols and stabilization after the last topology change.

## Depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Self-stabilization](../../local-distributed-algorithms/self-stabilization.md)
- [The mutual exclusion problem](../../mutual-exclusion-problem/the-mutual-exclusion-problem.md)

## Proof depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Self-stabilization](../../local-distributed-algorithms/self-stabilization.md)
- [The mutual exclusion problem](../../mutual-exclusion-problem/the-mutual-exclusion-problem.md)

## Sources

- Shlomi Dolev, Amos Israeli and Shlomo Moran, "Self-stabilization of dynamic systems assuming only read/write atomicity", *Distributed Computing* 7(1), 1993, pp. 3–16, [https://doi.org/10.1007/bf02278851](https://doi.org/10.1007/bf02278851) (main results of the paper, as summarized at its start).
- Shlomi Dolev, Amos Israeli and Shlomo Moran, "Self-stabilization of dynamic systems assuming only read/write atomicity", *Proceedings of the 9th Annual ACM Symposium on Principles of Distributed Computing (PODC 1990)*, 1990, pp. 103–117, [https://doi.org/10.1145/93385.93407](https://doi.org/10.1145/93385.93407) (preliminary version).
- George Varghese, *Self-Stabilization by Local Checking and Correction*, PhD thesis, Massachusetts Institute of Technology, 1992, [https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-583.pdf](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-583.pdf) (Sections 1.5.1, 1.5.2, 10.1.3 and 10.1.4, describing the model and composition result of the 1990 version).
