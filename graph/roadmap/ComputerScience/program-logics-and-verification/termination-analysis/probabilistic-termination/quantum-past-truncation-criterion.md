# A decidable truncation test characterizes finite quantum runtime

Let $C$ be a Clifford+T while program and $\sigma$ a well-formed initial state for $C$. For $n\in\mathbb N$, let $L_n(C,\sigma)$ be the sum of the weights of the first $n$ lifted reduction rounds from unit mass at $(C,\sigma)$, with $L_0(C,\sigma)=0$. For $n,c\in\mathbb N$, the comparison $L_n(C,\sigma)<c$ is uniformly decidable from the finite program and exact state descriptions and the integers $n,c$. The expected derivation length from $(C,\sigma)$ is finite if and only if

$$
\exists c\in\mathbb N\;\forall n\in\mathbb N,\qquad L_n(C,\sigma)<c.
$$

## Depends on

- [Reduction semantics of the Clifford+T while language](clifford-t-while-semantics.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Martin Avanzini, Georg Moser, Romain Péchoux and Simon Perdrix, "On the Hardness of Analyzing Quantum Programs Quantitatively", ESOP 2024, doi:10.1007/978-3-031-57267-8_2, arXiv:2312.13657v1, Section 2, Definition 2, p. 10; Appendix B, Lemma 2 and its proof, p. 30, and Theorem 6, fixed-input membership argument, p. 32.
