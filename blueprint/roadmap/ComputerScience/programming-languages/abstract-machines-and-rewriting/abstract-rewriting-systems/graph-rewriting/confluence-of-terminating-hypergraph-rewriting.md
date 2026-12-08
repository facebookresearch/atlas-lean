# Confluence of finite terminating hypergraph rewriting systems is undecidable

There is no algorithm that decides, given a finite hypergraph rewriting system that is terminating, whether it is confluent. Terminating term rewriting systems, in contrast, have decidable confluence by the critical pair lemma.

**Theorem.** The following problem is undecidable. Input: a finite hypergraph rewriting system $\mathcal{G} = \langle \mathcal{C}, \mathcal{R} \rangle$ in the sense of [hypergraph rewriting systems](hypergraph-rewriting-systems.md) that is terminating (finite node and edge label sets and a finite set of rules, all part of the input). Question: is $\mathcal{G}$ confluent? The undecidability holds already on inputs promised to be terminating: no algorithm answers correctly on every finite terminating system.

## Depends on

- [Hypergraph rewriting systems](hypergraph-rewriting-systems.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Newman's lemma](../../../../../Logic/first-order-logic/term-rewriting/newman-s-lemma.md)

## Expansion

The proof follows the Kapur–Narendran–Otto argument that ground confluence of terminating term rewriting is undecidable. From a Post instance $A = \langle u_1, \dots, u_n \rangle$, $B = \langle v_1, \dots, v_n \rangle$ of nonempty words one builds a finite terminating system $\mathcal{G}(A, B)$ with a single node label. One group of rules, $R_0$, chooses between replacing the start edge by an edge labeled with a separate control marker $\bowtie$, which is not one of the tile indices $1, \dots, n$, and checking a candidate solution; every hypergraph containing a $\bowtie$-edge reduces to the hypergraph with a single $\bowtie$-edge (Lemma 15.4.3); a second group tests whether an index sequence encoded as a hyperedge path is a solution, a third detects ill-formed hypergraphs, and a fourth collects garbage. If the instance has a solution, a host graph containing a whole solution chain rewrites to two different normal forms (Lemma 15.4.4). If it has none, every local peak joins in every context (Lemmas 15.4.5 and 15.4.6), and termination turns local confluence into confluence. So $\mathcal{G}(A, B)$ is confluent exactly when $\langle A, B \rangle$ has no solution.

For terminating term rewriting systems the problem is decidable: compute normal forms of all critical pairs (Knuth and Bendix). The hypergraph case fails because joinable critical pairs need not imply local confluence. A good expansion links pages for the correctness lemmas for $\mathcal{G}(A, B)$: its termination (Lemma 15.4.2), the reduction of every hypergraph containing a $\bowtie$-edge to the single $\bowtie$-edge (Lemma 15.4.3), two different normal forms from a host graph containing a solution chain (Lemma 15.4.4), and the joinability of all local peaks in all contexts for an instance without solution (Lemmas 15.4.5 and 15.4.6). Joinability of a single fixed critical pair is not the right criterion: in a finite, finitely branching terminating system it is decidable by exhausting the descendants of the pair.

## Sources

- Detlef Plump, "Hypergraph rewriting: critical pairs and undecidability of confluence", chapter 15 of M. R. Sleep, M. J. Plasmeijer and M. C. J. D. van Eekelen (eds.), *Term Graph Rewriting: Theory and Practice*, John Wiley & Sons, 201–213, 1993, read as the [accepted version](https://eprints.whiterose.ac.uk/id/eprint/243833/): Theorem 15.4.1 and its proof in Section 15.4.
