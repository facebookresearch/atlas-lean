# Non-reachability in Petri nets has a semilinear inductive invariant

Let $(N, M_0)$ be an ordinary Petri net whose net is [connected](../state-machines-marked-graphs-and-free-choice-nets/connected-and-strongly-connected-nets.md) and has at least one place and one transition, and $M_1$ a marking of $N$. If $M_1$ is not reachable from $M_0$, then there is a [semilinear set](../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md) $\mathcal{M}$ of markings of $N$ such that

1. $M_0 \in \mathcal{M}$;
2. if $M \in \mathcal{M}$ and $M [t\rangle M'$ for a transition $t$, then $M' \in \mathcal{M}$; and
3. $M_1 \notin \mathcal{M}$.

Conversely, a set with these three properties shows that $M_1$ is not reachable from $M_0$.

## Depends on

- [Semilinear set of vectors](../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)
- [Reachability set and reachability graph](../reachability-set-and-reachability-graph.md)
- [Connected and strongly connected nets](../state-machines-marked-graphs-and-free-choice-nets/connected-and-strongly-connected-nets.md)

## Proof depends on

- [Non-reachability in vector addition systems has a Presburger inductive invariant](presburger-inductive-invariants/non-reachability-in-vass-has-a-presburger-inductive-invariant.md)
- [Semilinear sets are the sets definable in Presburger arithmetic](semilinear-sets-are-the-presburger-definable-sets.md)

## Expansion

This page becomes ready once a page, resting on a settled source, relates ordinary Petri nets to the vector addition systems of [Non-reachability in vector addition systems has a Presburger inductive invariant](presburger-inductive-invariants/non-reachability-in-vass-has-a-presburger-inductive-invariant.md) (proof prerequisite).

## Sources

- J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of 18 June 2019, <https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf>, Theorem 3.2.24 ("Leroux 2012"), stated without proof, p. 66.
- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Corollary 8.4 (for vector addition systems, with an inductive invariant given by a Presburger formula), proved in Sections 3 to 8, pp. 4–20, and the Conclusion, pp. 20–21.
