# Checking local properties of the weak closure of an MSC graph is undecidable

For a fixed disjunction of two simple properties, each about the messages one process sends, it is undecidable whether every scenario implied by a given bounded MSC graph satisfies it, whereas checking such properties on the graph's own scenarios is decidable.

**Local properties.** A property of MSCs is *local* if it refers only to the events of one process $P_i$; local properties and their Boolean combinations do not depend on the chosen linearization of an MSC. The source makes this precise by fixing a specification logic, for example Boolean combinations of atomic properties, each a regular language over the events of a single process given by a deterministic finite automaton, and its negative results use only properties of a very limited form, such as "event $x$ never occurs on $P_i$" (Section 4.2). The theorem below uses two such properties of MSCs over processes $P_1, \dots, P_4$ whose messages may include pairs $(i, b)$ with $i \in \mathbb N$ and $b \in \{0, 1\}$ as well as other messages (each instance uses only finitely many of them): $\psi_1$ says that every message sent by $P_1$ to $P_2$ is a pair $(i, 1)$, and $\psi_2$ that every message sent by $P_4$ to $P_3$ is a pair $(i, 0)$. Each is local ($\psi_1$ depends only on the events of $P_1$, $\psi_2$ only on those of $P_4$).

**Theorem (Alur, Etessami and Yannakakis).** Given a bounded [MSC graph](msc-graphs.md) $G$ over the processes $P_1, \dots, P_4$ whose messages may include pairs $(i, b)$ as above as well as other messages, it is undecidable whether every MSC in the weak closure $L^w(G)$ satisfies $\neg\psi_1 \vee \neg\psi_2$ (Theorem 9 and its proof).

The property is fixed and the graph is the input. By contrast, checking LTL properties of $L(G)$ itself is PSPACE-complete for bounded graphs, and there are local properties $\varphi_1, \varphi_2$ such that, for a finite set of MSCs, checking $\varphi_1 \vee \varphi_2$ on every MSC of the weak closure is coNP-complete (Theorem 8).

## Depends on

- [MSC graphs](msc-graphs.md)
- [Weak closure and weak realizability of sets of MSCs](weak-closure-and-weak-realizability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Weak realizability of bounded MSC graphs is undecidable](weak-realizability-of-bounded-msc-graphs.md)
- [Marker reduction from one-sided to relaxed Post correspondence](one-sided-pcp-marker-reduction.md)
- [The four-process MSC graph for relaxed Post correspondence](relaxed-post-correspondence-msc-graph.md)
- [Fixed tags in the weak closure of the correspondence graph](fixed-tag-weak-closure-witness.md)

## Expansion

The proof uses the four-process graph from Theorem 1 on the marker-encoded instances from Lemma 2. The encoded components are nonempty and distinct within each pair. A one-sided solution gives a relaxed solution that takes the first component throughout on one side and the second throughout on the other. The fixed-tag criterion turns this solution into an implied but unspecified MSC that satisfies both local properties. Conversely, any implied MSC satisfying both properties gives such a relaxed solution. Thus on the encoded instances the disjunction holds throughout the weak closure exactly when the relaxed instance has no solution. The remaining step in Lemma 2's undecidability argument is to justify the undecidability of one-sided Post correspondence with nonempty component words: the source only sketches the appeal to the standard halting reduction. The uniform-choice equivalence is needed only on marker-encoded instances; arbitrary relaxed instances need not have a uniform-choice solution, and empty component words do not give the same boundedness argument for the graph.

## Sources

- Rajeev Alur, Kousha Etessami and Mihalis Yannakakis, "Realizability and verification of MSC graphs", *Theoretical Computer Science* 331(1):97–114, 2005, doi:10.1016/j.tcs.2004.09.034; read in the authors' open-access copy at <https://www.cis.upenn.edu/~alur/Icalp01.pdf>, the authors' manuscript of the journal version: Section 4.2 (local properties and their specification logic, Theorems 8 and 9 and the proof of Theorem 9) of that copy.
