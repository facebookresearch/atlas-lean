# Strong bisimilarity of labelled Petri nets is undecidable

Given two labelled ordinary place/transition Petri nets with initial markings, it is undecidable whether they are strongly bisimilar. This holds even under the promise that **each** net has at most two unbounded places.

Precisely, no predicate on natural numbers decidable by a multi-stack machine rejects every malformed pair code and agrees on every promised pair with strong bisimilarity of the initial markings. There is no requirement on valid pairs outside the promise.

## Depends on

- [Pairs of labelled ordinary Petri nets](labelled-net-pairs.md)
- [Strong bisimilarity of labelled Petri nets](strong-bisimilarity.md)
- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../../reachability-set-and-reachability-graph.md)
- [Boundedness and safeness of Petri nets](../../../../boundedness-and-safeness.md)
- [Decidability by multi-stack machines](../../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Two-counter halting reduces to failure of strong bisimilarity](halting-to-non-bisimilarity.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Remarks

The source's claims beyond the statement above.

Esparza and Nielsen (§4, PDF pp. 11–12) report decidability when both nets are BPP nets (one input place per transition), or when at least one net is deterministic up to bisimilarity: at each reachable marking, any two firings with the same label lead to strongly bisimilar markings. For injectively labelled nets they also report decidability and coincidence with trace equivalence, meaning equality of the sets of finite label sequences possible from the initial markings. See also [Language and trace equivalence of labeled Petri nets are undecidable](../language-and-trace-equivalence-are-undecidable.md).

## Sources

- Javier Esparza and Mogens Nielsen, [*Decidability Issues for Petri Nets: a survey*](https://arxiv.org/pdf/2411.01592v1), arXiv:2411.01592v1 (2024), §4, PDF p. 12 (Jančar’s undecidability result and the decidable cases), §2, PDF pp. 2–3 (injective labels and BPP), and §4, PDF p. 11 (determinism up to bisimilarity). The journal edition, *Journal of Information Processing and Cybernetics (EIK)* 30(3), 1994, pp. 143–160 (not read; unverified).
- Antonín Kučera and Petr Jančar, [*Equivalence-Checking on Infinite-State Systems: Techniques and Results*](https://arxiv.org/pdf/cs/0505025v1), arXiv:cs/0505025v1 (2005), whose first page states that the paper was accepted on 10 May 2005 to appear in *Theory and Practice of Logic Programming* (read 19 December 2026), §3.3.1, Example 4, pp. 24–25 (reduction), and p. 32 (attribution to Jančar). Their bibliography on p. 36 lists Petr Jančar, *Undecidability of bisimilarity for Petri nets and some related problems*, *Theoretical Computer Science* 148(2), 1995, pp. 281–301 (not read; unverified). The journal edition of Kučera and Jančar, *Theory and Practice of Logic Programming* 6(3), 2006, pp. 227–264 (not read; unverified).
- Sougata Bose, David Purser and Patrick Totzke, [*History-Deterministic Vector Addition Systems*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol279-concur2023/LIPIcs.CONCUR.2023.18/LIPIcs.CONCUR.2023.18.pdf), CONCUR 2023, LIPIcs 279, §5, Definition 12 and the paragraph before Lemma 13, p. 18:10 (undecidability of two-counter termination from zero).
