# Two-counter halting reduces to failure of strong bisimilarity

There is a total map $f:\mathbb N\to\mathbb N$ computed by a multi-stack machine on binary inputs with the following specification. On a valid two-counter program code $x$, output the pair code from the two-copy construction. On any malformed code, output the pair code for two identical nets with one empty place each, no transitions and alphabet size one.

For every $x$, both nets in $f(x)$ have at most two unbounded places each, and

$$
x\text{ is a valid code of a halting program}
\quad\Longleftrightarrow\quad
\text{the nets in }f(x)\text{ are not strongly bisimilar}.
$$

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Semi-simulation of a two-counter machine by a Petri net](counter-semi-simulation.md)
- [Two initial markings for the counter simulation net](paired-counter-net.md)
- [Pairs of labelled ordinary Petri nets](labelled-net-pairs.md)
- [Strong bisimilarity of labelled Petri nets](strong-bisimilarity.md)
- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../../reachability-set-and-reachability-graph.md)
- [Boundedness and safeness of Petri nets](../../../../boundedness-and-safeness.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Bisimilar states enable the same labels](../../../../../../process-calculi/bisimulation/has-out-label-iff.md)

## Expansion

Kučera and Jančar give the construction in full but leave its correctness as an exercise, with an outline only: an unfaithful zero move can be answered so that both nets reach the same marking, and a faithful run must be copied by the other net up to the unmatched `hlt`. A good expansion cites a read source with the complete proof, such as Jančar's article in *Theoretical Computer Science* 148(2), 1995, pp. 281–301 (not read; unverified), or proves on separate pages that a relation built from a nonhalting run is a strong bisimulation, that along a halting run the second net cannot answer the final `hlt`, that the map is computable and that only the counter places can be unbounded.

The [undecidability theorem](undecidability.md) also needs the halting set of the [semi-simulation page](counter-semi-simulation.md) to be undecidable, for exactly its combined test-and-decrement instructions and its record code. The [universality page](../../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) states zero-start halting for a generic model with separate increment, decrement and zero-test operations. Bose, Purser and Totzke (CONCUR 2023, §5, Definition 12 and the paragraph before Lemma 13, p. 18:10) state undecidability of zero-start termination for machines whose states each carry either one increment or a zero test paired with a decrement of the same counter, termination meaning a visit to the final state. A good expansion also records the passage from such machines to the codes of the semi-simulation page (start at $1$, halt on entering $n$) from a read source, or a page with that step.

## Sources

- Antonín Kučera and Petr Jančar, [*Equivalence-Checking on Infinite-State Systems: Techniques and Results*](https://arxiv.org/pdf/cs/0505025v1), arXiv:cs/0505025v1 (2005), whose first page states that the paper was accepted on 10 May 2005 to appear in *Theory and Practice of Logic Programming* (read 19 December 2026), §2.1, Definition 4 and the game following it, pp. 4–5, and §3.3.1, Example 4, pp. 24–25 (Figure 6 and the concluding criterion for the attacker to win).
- Javier Esparza and Mogens Nielsen, [*Decidability Issues for Petri Nets: a survey*](https://arxiv.org/pdf/2411.01592v1), arXiv:2411.01592v1 (2024), §4, PDF pp. 9–10 and 12 (halting corresponds to inequivalence; two unbounded places). The malformed-input case fixes the map outside the program codes.
- Sougata Bose, David Purser and Patrick Totzke, [*History-Deterministic Vector Addition Systems*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol279-concur2023/LIPIcs.CONCUR.2023.18/LIPIcs.CONCUR.2023.18.pdf), CONCUR 2023, LIPIcs 279, §5, Definition 12 and the paragraph before Lemma 13, p. 18:10 (instruction forms of their two-counter machines and undecidability of zero-start termination).
