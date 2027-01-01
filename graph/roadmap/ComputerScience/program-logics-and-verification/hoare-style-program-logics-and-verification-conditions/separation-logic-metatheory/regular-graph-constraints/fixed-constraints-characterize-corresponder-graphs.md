# Fixed graph constraints characterize corresponder graphs

**Lemma.** There exist two finite pointer graphs $P$ and $Q$ such that, for every heap $H$,

$$
H\text{ is a corresponder graph}\quad\Longleftrightarrow\quad (H\to P)\ \land\ (H\nrightarrow Q).
$$

Here $H\to P$ means that a homomorphism to $P$ exists, and $H\nrightarrow Q$ means that no homomorphism to $Q$ exists. The same $P$ and $Q$ work for all heaps, independently of the chain lengths and attachment positions.

## Proof sketch

The source gives $P$ in Figure 5 and seventeen obstruction graphs $Q_0,\ldots,Q_{16}$ in Figures 7–23. The graph $P$ is a first approximation: every corresponder graph maps to it, but some other heaps do as well. The obstruction tests exclude cycles, enforce agreement of paths that should end at the same vertex, synchronize the lengths of the upper and lower chains, enforce the root markers and ordering of attachments, and rule out extraneous edge targets. For example, $Q_4$ forces the label sequences $121$ and $12212$ from the root to end at differently colored vertices. In a corresponder graph both sequences reach $U_1$, the second vertex of the upper chain, so no homomorphism to $Q_4$ exists. Proposition 37 verifies that a heap mapping to $P$ and to none of the obstruction graphs must be a corresponder graph, and that every corresponder graph passes these tests.

The graph $Q$ is the sum of the obstruction graphs: take disjoint copies, identify their roots and identify their null vertices, and retain the edges of each copy. In each summand the root's only label-$2$ successor is null. Therefore in a heap mapping to the sum, paths from the root to ordinary vertices must leave the root by its unique label-$1$ edge, and their images cannot switch summands without revisiting the root or null. This makes a homomorphism to the sum equivalent to a homomorphism to some summand on the class of heaps, as in Proposition 30.

## Depends on

- [Graph](pointer-graph.md)
- [Heap](is-heap.md)
- [Corresponder graphs](corresponder-graphs.md)
- [Satisfying a regular graph constraint](satisfies.md)

## Proof depends on

- [Homomorphism](is-hom.md) — images of paths preserve the label sequence and the distinguished endpoints; the sum argument also uses the heap's reachability and unique labeled successors.

## Remarks

The cited version is an unrefereed technical report.

## Sources

- Viktor Kuncak and Martin Rinard, *Typestate Checking and Regular Graph Constraints*, MIT-LCS-TR-863, 2002, [arXiv version 1](https://arxiv.org/pdf/cs/0408014v1). Section 3.3, Proposition 37, statement on p. 13, with Figure 5 and Figures 7–23; Section 2.9.2, Definition 28 and Propositions 29–30, pp. 7–8, for the finite sum. Proposition 18, p. 4, gives the path test.
