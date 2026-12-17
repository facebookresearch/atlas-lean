# Confluence of finite terminating hypergraph rewriting systems is undecidable

There is no algorithm that decides, given a finite hypergraph rewriting system that is terminating, whether it is confluent. Terminating term rewriting systems, in contrast, have decidable confluence by the critical pair lemma.

**Theorem.** The following problem is undecidable. Input: a finite hypergraph rewriting system $\mathcal{G} = \langle \mathcal{C}, \mathcal{R} \rangle$ in the sense of [hypergraph rewriting systems](hypergraph-rewriting-systems.md) that is terminating (finite node and edge label sets and a finite set of rules, all part of the input). Question: is $\mathcal{G}$ confluent? The undecidability holds already on inputs promised to be terminating: no algorithm answers correctly on every finite terminating system.

## Depends on

- [Hypergraph rewriting systems](hypergraph-rewriting-systems.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Newman's lemma](../../../../Logic/first-order-logic/term-rewriting/newman-s-lemma.md)
- [Hypergraphs containing the control marker reduce to that marker](marker-garbage-collection.md)

## Expansion

Plump adapts the Kapur–Narendran–Otto ground-confluence reduction. From a Post correspondence instance $A=(u_1,\ldots,u_n)$, $B=(v_1,\ldots,v_n)$ of nonempty words, the construction effectively produces a finite system $\mathcal G(A,B)$ with one node label. The full construction has four rule groups: $R_0$ either replaces the start edge by a fresh control marker $\bowtie$ distinct from every tile index or initiates a candidate check; $R_1$ tests the index sequence encoded by an edge chain; $R_2$ detects malformed configurations; and $R_3$ collects garbage. The [marker reduction lemma](marker-garbage-collection.md) gives the first rule of $R_0$ and the garbage rules used in Lemma 15.4.3, but not the full construction.

Termination of the full system (Lemma 15.4.2) is a separate obligation. If a nonempty solution sequence exists, the solution-chain host has two distinct normal forms (Lemma 15.4.4). If no solution exists, a check initiated by the second $R_0$ schema reduces to the single marker (Lemma 15.4.5), and every one-step peak in an arbitrary host has a common reduct (the local-confluence argument in Lemma 15.4.6). Newman's lemma then uses termination to yield confluence. These steps establish that $\mathcal G(A,B)$ is confluent exactly when the instance has no solution.

For terminating term rewriting, the [critical pair lemma](../../../../Logic/first-order-logic/automated-deduction/critical-pair-lemma.md) justifies deciding confluence by computing the critical pairs and checking their joinability via normalization. In hypergraph rewriting, ordinary joinability of all critical pairs need not imply local confluence: an enclosing graph can prevent the joining derivations from extending. This is a failure of the criterion, not of the fixed-pair test: in a finitely branching terminating system one can decide whether a fixed pair joins by exhausting the descendants of both sides.

## Sources

- Detlef Plump, "Hypergraph rewriting: critical pairs and undecidability of confluence", chapter 15 of M. R. Sleep, M. J. Plasmeijer and M. C. J. D. van Eekelen (eds.), *Term Graph Rewriting: Theory and Practice*, John Wiley & Sons, 201–213, 1993, read as the [accepted version](https://eprints.whiterose.ac.uk/id/eprint/243833/): Theorem 15.4.1 and its proof in Section 15.4.
