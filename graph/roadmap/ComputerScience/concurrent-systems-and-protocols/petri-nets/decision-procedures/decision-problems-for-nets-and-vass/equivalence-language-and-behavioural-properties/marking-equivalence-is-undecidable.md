# Equality of reachability sets of Petri nets is undecidable

For two ordinary Petri nets on the same indexed places, marking equivalence is undecidable (Hack), even when each of the two nets has at most five unbounded places (Jančar). Ordinary means that every arc has weight one. A place is unbounded if for each $k\in\mathbb N$ some reachable marking has more than $k$ tokens there. The bound concerns unbounded places, not the total number of places.

For two vector addition systems of the same dimension $d\ge 1$, each given by a finite set of displacement vectors in $\mathbb Z^d$ and an initial vector in $\mathbb N^d$, it is likewise undecidable whether their reachability sets are equal (Hack).

Use the ordinary pair codes of marking equivalence, rejecting malformed inputs. A pair of vector addition systems is coded, by a convention of this page, as the weighted pair code of two nets with places $1,\dots,d$: each net has the system's initial vector as initial marking and, for each displacement vector $v$, one transition with input weight $\max(-v_i,0)$ and output weight $\max(v_i,0)$ at place $i$. Firing that transition adds $v$ exactly when the result stays in $\mathbb N^d$. The valid codes for this clause are the weighted pair codes with $r\ge 1$ in which no place is both an input and an output of the same transition; all other inputs are rejected. Undecidability on a restricted class means that no total multi-stack decision procedure gives the correct equality answer on all pairs in the class.

## Remarks

The source's claims beyond the statement above. Esparza and Nielsen, §4, PDF p. 10, report that marking equivalence on bounded nets is decidable but not primitive recursively decidable. They also report decidability for classes with effectively computable semilinear reachability sets. See [Boundedness and safeness of Petri nets](../../../boundedness-and-safeness.md) and [Semilinear set of vectors](../../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md).

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../reachability-set-and-reachability-graph.md)
- [Marking equivalence of Petri nets](marking-equivalence-and-comparison-nets/marking-equivalence.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Vector addition systems](../../../vector-addition-systems.md)

## Proof depends on

- [Inclusion of reachability sets of Petri nets is undecidable](reachability-set-inclusion-is-undecidable.md)
- [Reachability set inclusion reduces to marking equivalence](marking-equivalence-and-comparison-nets/reachability-inclusion-reduces-to-marking-equivalence.md) (the weighted construction to adapt, not a reduction to ordinary nets).
- [Two-counter machines are universal](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

- Supply the unit-weight adaptation of Hack's reduction from inclusion, whose starting point is Rabin's reduction from Hilbert's tenth problem via weak computation of Diophantine polynomials.
- Give a proved construction of Jančar's semi-simulation in which a zero branch can be taken with tokens still on the counter place.
- Show how the two variants with five unbounded places have different reachability sets exactly when the simulated machine halts.
- Supply a proof of the vector addition system clause, which the refined cover result uses.

## Sources

- Javier Esparza and Mogens Nielsen, *Decidability Issues for Petri Nets: a Survey*, [arXiv:2411.01592v1](https://arxiv.org/abs/2411.01592v1), §2 and §4, PDF pp. 2 and 9–10, for the ordinary convention, both undecidability results, proof outlines and decidable cases. Journal edition: *Journal of Information Processing and Cybernetics (EIK)* 30(3), 1994, pp. 143–160 (not read; unverified). The survey attributes the five-place result to Petr Jančar, *Decidability Questions for Bisimilarity of Petri Nets and Some Related Problems*, STACS 1994, pp. 581–594 (not read; unverified).
- Michel Henri Theodore Hack, [*Decidability Questions for Petri Nets*](https://dspace.mit.edu/server/api/core/bitstreams/a55d3a10-0dfc-476c-a56e-282be9357f75/content), MIT PhD thesis, 1976, §6.1, p. 94, for Rabin's approach; §7.4, Theorem 7.3, pp. 122–125, for the weighted reduction; §11.3, p. 173, notes a modification for self-loop-free ordinary nets without giving it there.
- Rémi Bonnet, Alain Finkel, Jérôme Leroux and Marc Zeitoun, [*Model Checking Vector Addition Systems with One Zero-Test*](https://arxiv.org/abs/1205.4458v2), *Logical Methods in Computer Science* 8(2:11), 2012, read in the published text on arXiv, Definition 3.2, p. 7, for vector addition systems and their reachability sets, and the proof of Theorem 5.1, p. 13, for the vector addition system clause, which that proof uses as a known result, citing H. Baker's 1973 memo on Rabin's inclusion proof and Michel Hack, *The Equality Problem for Vector Addition Systems Is Undecidable*, *Theoretical Computer Science* 2(1), 1976, pp. 77–95 (not read; unverified).
