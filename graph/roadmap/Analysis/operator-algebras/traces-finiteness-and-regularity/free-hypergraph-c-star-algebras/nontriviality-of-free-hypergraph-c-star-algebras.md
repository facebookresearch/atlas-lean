# Whether a free hypergraph C*-algebra is zero is undecidable

No algorithm decides, given a finite hypergraph, whether its free hypergraph C*-algebra is zero, equivalently whether the hypergraph has no quantum representation on a nonzero Hilbert space; this is the inverse sandwich conjecture.

**Theorem (Fritz).** There is no algorithm to determine, for a given finite hypergraph $H$, whether $C^*(H) = 0$.

The algebra $C^*(H)$ is nonzero exactly when $H$ has a quantum representation on some nonzero Hilbert space. The problem remains undecidable when every edge of $H$ has at most $3$ vertices, a result of Atserias, Kolaitis and Severini. The set of $H$ with $C^*(H) = 0$ is semi-decidable, and the halting problem reduces to the problem (through the word problem for groups), so it has the [Turing degree](../../../../TheoryOfComputation/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-degree-of.md) of the [halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/halting-set.md). Its commutative analogue asks whether some set of vertices meets every edge in exactly one vertex; for finite hypergraphs it is a Boolean satisfiability problem, hence decidable, and it is [NP-complete](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md), by the NP-completeness of 1-in-3-SAT, as the source notes. As a problem on finite set systems it is the [exact hitting set problem](../../../../TheoryOfComputation/np-completeness/set-systems-and-location/exact-hitting-set/exact-hitting-set-np-complete.md).

## Depends on

- [Free hypergraph C*-algebras](free-hypergraph-c-star-algebra.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Turing degree of a predicate](../../../../TheoryOfComputation/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/halting-set.md)
- [NP-complete decision problems](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Karp's HITTING SET is NP-complete](../../../../TheoryOfComputation/np-completeness/set-systems-and-location/exact-hitting-set/exact-hitting-set-np-complete.md)

## Expansion

- Prove that the halting problem reduces, through the word problem for finitely presented groups, to deciding whether a finite binary linear constraint system over $\mathbb{Z}_2$ admits a perfect commuting-operator strategy on a nonzero Hilbert space (used without proof in Fritz 2020, arXiv:1808.09220v3, Section 3, p. 13, paragraph after Theorem 3.1, citing Slofstra 2016).
- Prove that there is a computable reduction sending each finite binary linear constraint system over $\mathbb{Z}_2$ to a finite hypergraph $H$ whose free hypergraph C*-algebra $C^*(H)$ is nonzero if and only if the system admits a quantum solution on a nonzero Hilbert space (used without proof in Fritz 2020, arXiv:1808.09220v3, Section 3, Theorem 3.1, p. 13, citing Fritz 2021, Corollary 11).
- Prove that the problem of determining whether $C^*(H) = 0$ for a finite hypergraph $H$ is semi-decidable (used without proof in Fritz 2020, arXiv:1808.09220v3, Section 3, p. 13, citing Fritz, Netzer, and Thom 2014).
- Prove that every free hypergraph C*-algebra $C^*(H)$ is computably isomorphic to $C^*(H')$ for a finite hypergraph $H'$ in which every edge has cardinality $3$ and any two distinct edges intersect in at most one vertex (Fritz 2020, arXiv:1808.09220v3, Section 2, Lemma 2.15, p. 9).

## Sources

- Tobias Fritz, "Quantum logic is undecidable", *Archive for Mathematical Logic* 60(3–4), 2021, pp. 329–341, <https://doi.org/10.1007/s00153-020-00749-0>: Corollary 11 (cited after the paper below, which restates it).
- Tobias Fritz, "Curious properties of free hypergraph C*-algebras", *Journal of Operator Theory* 83(2), 2020, pp. 423–445, <https://doi.org/10.7900/jot.2018oct18.2240>; read as arXiv:1808.09220v3, <https://arxiv.org/abs/1808.09220v3>: Theorem 3.1, the paragraph after it, Remark 3.2 and Remark 3.3, in the paragraph "Nontriviality" of Section 3 of that version.
- Albert Atserias, Phokion G. Kolaitis and Simone Severini, "Generalized satisfiability problems via operator assignments", in *Fundamentals of Computation Theory (FCT 2017)*, Lecture Notes in Computer Science 10472, Springer, 2017, pp. 56–68, <https://doi.org/10.1007/978-3-662-55751-8_6> (cited after the paper above, for the restriction to edges with at most 3 vertices).
