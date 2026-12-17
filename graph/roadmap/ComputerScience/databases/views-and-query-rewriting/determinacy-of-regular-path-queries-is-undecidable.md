# Determinacy of regular path queries is undecidable

No algorithm decides, given finitely many regular path queries (views) and another regular path query over the same alphabet, whether the views determine the query on edge-labeled graphs. Both the finite and the unrestricted versions are co-r.e.-hard; the finite version is co-r.e.-complete.

**Setting (Głuch, Marcinkowski and Ostropolski-Nalewaja).** Structures are directed graphs whose edges carry labels from a finite alphabet $\Sigma$ (relational structures with binary predicates from $\Sigma$). For a regular language $Q \subseteq \Sigma^\ast$, the *regular path query* $Q$ returns on a structure $\mathbb{D}$ the set $Q(\mathbb{D})$ of pairs $(x, y)$ of vertices joined by a directed path whose label word belongs to $Q$. A finite set $\mathcal{Q}$ of regular path queries *determines* a regular path query $Q_0$ if any two structures $\mathbb{D}_1, \mathbb{D}_2$ with $Q(\mathbb{D}_1) = Q(\mathbb{D}_2)$ for all $Q \in \mathcal{Q}$ satisfy $Q_0(\mathbb{D}_1) = Q_0(\mathbb{D}_2)$; in the *finite* version the structures range over finite graphs, in the *unrestricted* version over all graphs. The input gives the regular languages, for instance by finite automata.

**Theorem (Głuch, Marcinkowski and Ostropolski-Nalewaja).** The query determinacy problem for regular path queries is undecidable, in both the finite and the unrestricted version: both are co-r.e.-hard. Finite non-determinacy is recursively enumerable, so the finite version is co-r.e.-complete.

Undecidability had previously been known only when $Q_0$ may be context-free. Determinacy is decidable when every language consists of a single word (path queries, a result of Afrati), and it differs from the stronger notions of monotone determinacy and rewritability, which are decidable for regular path queries.

## Depends on

- [Determinacy of a query by views](determinacy-of-a-query-by-views.md)
- [Language denoted by a regular expression](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md)
- [The arithmetical class $\Pi_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Co-recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [An Escape step can extend a homomorphism](escape-step-extends-homomorphisms.md)

## Expansion

The starting problem (Definition IV.1) asks whether a finite directed square grid of positive side length can be shaded using a given finite set of shades containing black. Horizontal edges point right and vertical edges point up. The bottom-left vertical edge and upper-right horizontal edge must be black, and no directed path of length two may have an ordered pair of direction-and-shade labels on the forbidden list. The reduction needs the encoding of Turing-machine acceptance on empty input as existence of such a grid. Lemma IV.2 states undecidability but does not give that encoding.

The query reduction needs the explicit construction of the views $\mathcal{Q}$ and target $Q_0$ from the tiling instance, the red–green characterization of non-determinacy, and the rules of Escape. The one-step extension lemma supplies compatible homomorphisms one move at a time. The remaining Escape argument needs to show that the union of a play satisfies the regular constraints and to iterate the extension lemma to obtain a winning play from a red–green counterexample.

For correctness, show that with no valid grid, any Escape play from a green $Q_0$ chain eventually produces a red $Q_0$ path between the same endpoints. This requires restricting the initial chain, ruling out the patterns forbidden in a winning play, identifying the resulting grid after forgetting the shades, and then restoring the shades to detect a violated tiling condition. Conversely, a valid grid supplies shades for a finite red–green counterexample. Composing these steps with the machine encoding must send accepting machines to negative determinacy instances and non-accepting machines to positive instances, establishing co-r.e.-hardness in both the finite and unrestricted cases.

## Sources

- Grzegorz Głuch, Jerzy Marcinkowski and Piotr Ostropolski-Nalewaja, "Can One Escape Red Chains? Regular Path Queries Determinacy is Undecidable", Proceedings of the 33rd Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2018), pp. 492–501, 2018, <https://doi.org/10.1145/3209108.3209120>; Theorem I.1 with the remark that follows it (co-r.e.-hardness of both versions), Section II, "Preliminaries" (structures and regular path queries), and Section IV, "The Reduction" (the tiling problem and the reduction), whose correctness is proved in Sections V to X of arXiv:1802.01554v1, read at <https://arxiv.org/abs/1802.01554v1>.
