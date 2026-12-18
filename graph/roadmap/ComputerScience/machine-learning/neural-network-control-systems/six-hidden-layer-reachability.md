# Undecidable NNCS reachability in three dimensions with six hidden layers

Fix the plant $P(x,u)=u$ on three-dimensional states and controls. The input is a controller $N:\mathbb R^3\to\mathbb R^3$ with exactly six hidden layers, a point $s\in\mathbb Q^3$, an index $j\in\{1,2,3\}$ and a value $v\in\mathbb N$. All weights are integers. Biases are rational and each activation is the identity or ReLU, as in the projection-plant problem.

**Corollary 1.** With the singleton and coordinate encoding, it is undecidable whether

$$
\exists k\in\mathbb N,\qquad (N^k(s))_j=v.
$$

This tests only the indicated coordinate, including at $k=0$. The other two coordinates are unrestricted. The number of hidden layers is fixed, not their widths.

## Depends on

- [NNCS reachability with a projection plant](projection-plant-reachability.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): the halting problem used in the construction for Theorem 1.

## Sources

- Christian Schilling and Martin Zimmermann, [*The Reachability Problem for Neural-Network Control Systems*](https://link.springer.com/content/pdf/10.1007/978-3-031-73741-1_27.pdf), AISoLA 2023, LNCS 14129 (2025), §2, Definition 1, p. 457 (neurons); §3, Proposition 1 and proof of Theorem 1, pp. 459–460 (reduction and plant), Corollary 1, p. 460 (dimension, depth, weights and sets).
- Schilling and Zimmermann, [arXiv:2407.04988v2](https://arxiv.org/pdf/2407.04988v2), 2024, §2, Definition 1, p. 3; §3, Proposition 1, proof of Theorem 1 and Corollary 1, pp. 5–6.
