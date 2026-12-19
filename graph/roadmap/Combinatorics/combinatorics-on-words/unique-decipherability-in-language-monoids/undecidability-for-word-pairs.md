# Undecidability for pairs of binary words

Let $A=\{a,b\}$ and $B=\{c,d\}$ be disjoint. In $A^*\times B^*$ multiply pairs by concatenating in each coordinate, so that $(u,t)(v,s)=(uv,ts)$. Either word in a pair may be empty.

No algorithm decides, on input a finite set $P\subseteq A^*\times B^*$, whether $P$ freely generates its submonoid. The test is whether $P$ is a code: whenever two nonempty sequences of pairs from $P$ give the same concatenated first words **and** the same concatenated second words, the sequences must agree in length and in every pair.

The input is a finite list representing its set of entries, with no bound on its size. Repetition in the list does not introduce a new generator. The empty set passes the test.

## Depends on

- [Codes in a semigroup](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/is-code.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability for a fixed number of word pairs](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/freeness-of-3-3-natural-matrices-with-13.md) — the word-pair assertion at $k=13$, not the matrix assertion.

## Sources

- Juhani Karhumäki and Aleksi Saarela, [*The Unique Decipherability in the Monoid of Regular Languages is Undecidable*](https://amsaar.gitlab.io/articles/kasa11ibarra.pdf), *Fundamenta Informaticae* 110 (2011), §2, Lemma 2.1 and the preceding problem definition.
- Julien Cassaigne and François Nicolas, [*On the decidability of semigroup freeness*](https://arxiv.org/abs/0808.3112v4), *RAIRO – Theoretical Informatics and Applications* (2012), arXiv:0808.3112v4, Definitions 1.1 and 1.7, Example 1.10 and Corollary 7.19 (the fixed-size result).
