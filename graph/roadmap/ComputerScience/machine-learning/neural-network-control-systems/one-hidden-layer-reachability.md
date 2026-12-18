# Undecidable NNCS reachability with one hidden layer

**Corollary 2.** Fix the plant $P(x,u)=u$ and allow the common state and control dimension $d\ge 1$ to vary with the input. Give a controller $N:\mathbb R^d\to\mathbb R^d$ with exactly one hidden layer of arbitrary width, integer weights, rational biases and identity or ReLU activations. Give also a single initial point $s\in\mathbb Q^d$, a coordinate $1\le j\le d$ and a constant $v\in\mathbb N$, using the singleton and coordinate encoding.

There is no decision procedure for whether the trajectory reaches the hyperplane $x_j=v$, that is, whether $(N^k(s))_j=v$ for some $k\in\mathbb N$, including zero. No condition is imposed on the other coordinates.

## Depends on

- [NNCS reachability with a projection plant](projection-plant-reachability.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): the halting problem from Proposition 1.

## Expansion

- Start with the particular two-counter simulation used for [Undecidable NNCS reachability in three dimensions with six hidden layers](six-hidden-layer-reachability.md). Specify the parallel tracks of Figure 5(a) and their initial values. Show that seven updates of the wide network simulate one update of the original network.
- Account for the single coordinate in Corollary 2. The construction before it conjoins the old target with a test that the first component of the seven-position clock in Figure 5(b) is one. Make explicit how to exclude intermediate hits with just one output equality, including the test at time zero.

## Sources

- Christian Schilling and Martin Zimmermann, [*The Reachability Problem for Neural-Network Control Systems*](https://link.springer.com/content/pdf/10.1007/978-3-031-73741-1_27.pdf), AISoLA 2023, LNCS 14129 (2025), §2, Definition 1, p. 457 (neurons); §3, Proposition 1 and proof of Theorem 1, p. 459 (halting problem and plant), discussion after Corollary 1, pp. 460–461 (tracks and clock), Corollary 2, p. 461 (statement), Figure 5, p. 462.
- Schilling and Zimmermann, [arXiv:2407.04988v2](https://arxiv.org/pdf/2407.04988v2), 2024, §2, Definition 1, p. 3; §3, Proposition 1 and proof of Theorem 1, p. 5, discussion on pp. 6–7, Corollary 2, p. 8, and Figure 5, p. 9.
