# Non-reachability in Petri nets has a semilinear inductive invariant

Let $(N, M_0)$ be an ordinary Petri net whose net is [connected](../state-machines-marked-graphs-and-free-choice-nets/connected-and-strongly-connected-nets.md) and has at least one place and one transition, and $M_1$ a marking of $N$. If $M_1$ is not reachable from $M_0$, then there is a [semilinear set](../../../../TheoryOfComputation/context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/is-semilinear.md) $\mathcal{M}$ of markings of $N$ such that

1. $M_0 \in \mathcal{M}$;
2. if $M \in \mathcal{M}$ and $M [t\rangle M'$ for a transition $t$, then $M' \in \mathcal{M}$; and
3. $M_1 \notin \mathcal{M}$.

Conversely, a set with these three properties shows that $M_1$ is not reachable from $M_0$.

## Depends on

- [Semilinear set of vectors](../../../../TheoryOfComputation/context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/is-semilinear.md)
- [Reachability set and reachability graph](../reachability-set-and-reachability-graph.md)
- [Connected and strongly connected nets](../state-machines-marked-graphs-and-free-choice-nets/connected-and-strongly-connected-nets.md)

## Proof depends on

- [Non-reachability in vector addition systems has a Presburger inductive invariant](presburger-inductive-invariants/non-reachability-in-vass-has-a-presburger-inductive-invariant.md)
- [Semilinear sets are the sets definable in Presburger arithmetic](semilinear-sets-are-the-presburger-definable-sets.md)

## Expansion

This page becomes ready once a page relates ordinary Petri nets to the vector addition systems of Leroux's proof (proof prerequisite): for an ordinary Petri net $N$, a vector addition system $\mathcal{V}$ and an injective affine map $\iota$ from the markings of $N$ to configurations of $\mathcal{V}$ such that $M'$ is reachable from $M$ in $N$ exactly when $\iota(M) \xrightarrow{*} \iota(M')$, and $M [t\rangle M'$ implies $\iota(M) \xrightarrow{*} \iota(M')$. The preimage under $\iota$ of a Presburger forward invariant that contains $\iota(M_0)$ and not $\iota(M_1)$ is then the set $\mathcal{M}$. Leroux's proof for vector addition systems is decomposed in [Presburger inductive invariants for vector addition systems](presburger-inductive-invariants/README.md).

## Sources

- J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of 18 June 2019, <https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf>, Theorem 3.2.24 ("Leroux 2012"), stated without proof, p. 66.
- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Corollary 8.4 (for vector addition systems, with an inductive invariant given by a Presburger formula), proved in Sections 3 to 8, pp. 4–20, and the Conclusion, pp. 20–21.
