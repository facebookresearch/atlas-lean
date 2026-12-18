# Kanj-Nakhleh-Than-Xia NP-completeness of tree containment

Deciding whether a rooted phylogenetic network displays a given rooted phylogenetic tree is NP-complete; so are related questions such as whether two networks display a common tree.

A rooted phylogenetic network $N$ on leaf set $X$ with $\lvert X\rvert\ge2$ displays a rooted phylogenetic tree $T$ on $X$ if $N$ contains a subgraph that is a subdivision of $T$ whose leaves are the leaves of $N$ with the same labels; the root of $T$ may correspond to any vertex of $N$. TREE CONTAINMENT asks, given $(N,T)$, whether $N$ displays $T$.

**Theorem (Kanj–Nakhleh–Than–Xia, 2008).** Under the hypotheses above, TREE CONTAINMENT is NP-complete, and deciding whether two given networks display a common tree is NP-complete:

$$
\mathrm{TreeContainment}\in\mathrm{NP}\quad\text{and}\quad \mathrm{SAT}\le_{p}\mathrm{TreeContainment}.
$$

Membership in NP holds because a choice of one incoming arc per reticulation is a certificate: after deleting the other incoming arcs, repeatedly deleting unlabelled vertices of out-degree zero, deleting the path from the root down to the first vertex of out-degree at least two, and suppressing vertices of in-degree and out-degree one, isomorphism with $T$ is checked in polynomial time. Hardness is by a reduction from satisfiability in which reticulation choices encode truth assignments.

## Depends on

None.

## Proof depends on

- [Cook–Levin theorem: SAT is NP-complete](../../../../TheoryOfComputation/np-completeness/cook-levin/cook-levin-sat-np-complete.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Displayed trees of rooted networks via reticulation edge choices.
2. Reduction from 3-SAT encoding variable choices by reticulations.
3. NP-completeness of tree containment and related problems.

## Sources

- [I. A. Kanj, L. Nakhleh, C. Than and G. Xia, *Seeing the trees and their branches in the network is hard*, Theoretical Computer Science (2008)](https://doi.org/10.1016/j.tcs.2008.04.019)
