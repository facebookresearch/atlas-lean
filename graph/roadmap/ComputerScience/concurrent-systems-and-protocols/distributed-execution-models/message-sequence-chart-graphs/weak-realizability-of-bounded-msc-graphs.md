# Weak realizability of bounded MSC graphs is undecidable

It is undecidable whether a bounded MSC graph is weakly realizable, that is, whether its set of scenarios is closed under the scenarios that every distributed implementation must also produce, although the same question is coNP-complete for finite sets of MSCs.

**Theorem (Alur, Etessami and Yannakakis).** Given a bounded [MSC graph](msc-graphs.md) $G$, it is undecidable whether $G$ is weakly realizable, that is, whether $L(G) = L^w(G)$ (Theorem 1).

The graph is the input. For a finite set of MSCs weak realizability is coNP-complete, and safe realizability of bounded MSC graphs is decidable.

## Depends on

- [MSC graphs](msc-graphs.md)
- [Weak closure and weak realizability of sets of MSCs](weak-closure-and-weak-realizability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [One-sided Post correspondence](one-sided-post-correspondence.md)
- [Relaxed Post correspondence](relaxed-post-correspondence.md)
- [The marker encoding preserves one-sided Post correspondence solutions](pcp-marker-encoding-forward.md)
- [Four-process MSC graph of a relaxed Post correspondence instance](relaxed-pcp-four-process-msc-graph.md)

## Expansion

Establish undecidability of designated-start one-sided Post correspondence by showing that the halting reduction yields a solution with the right word a prefix of the left at each tile boundary. To complete Lemma 2, justify the converse of the marker encoding on an undecidable input family. With unrestricted empty entries the converse fails: for the single pair $(\varepsilon,a)$, the encoded ordinary pair gives a relaxed solution by taking its nonempty entry on opposite sides on two successive uses. For the four-process construction, show boundedness on the hard family by checking strong connectivity on the active processes of every cycle; an empty tile word supplies no communication between $P_2$ and $P_3$. Then prove Claim 1 in both directions under FIFO matching: a relaxed solution gives a valid chart in the weak closure but outside the graph language, and such a chart gives the prefix condition and a position with genuinely different words. Equal tile entries require care because different bit tags alone do not establish different words.

## Sources

- Rajeev Alur, Kousha Etessami and Mihalis Yannakakis, "Realizability and verification of MSC graphs", *Theoretical Computer Science* 331(1):97–114, 2005, doi:10.1016/j.tcs.2004.09.034; read in the authors' open-access copy at <https://www.cis.upenn.edu/~alur/Icalp01.pdf>, the authors' manuscript of the journal version: Theorem 1, Lemma 2 and their proofs in Section 3.1 of that copy.
