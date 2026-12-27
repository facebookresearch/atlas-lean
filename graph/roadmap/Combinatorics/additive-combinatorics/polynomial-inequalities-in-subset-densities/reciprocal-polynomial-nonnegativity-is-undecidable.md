# Undecidability of polynomial nonnegativity on reciprocals of positive integers

Let $S=\{1/n:n=1,2,3,\ldots\}$. There is no algorithm that takes an integer $k\ge 2$ and a polynomial $p\in\mathbb Z[x_1,\ldots,x_k]$ and decides whether

$$
p(x_1,\ldots,x_k)\ge 0\qquad\text{for every }(x_1,\ldots,x_k)\in S^k.
$$

The dimension $k$ is part of the input. In the [reciprocal-grid problem for graph densities](../../../GraphTheory/extremal-graph-theory/triangle-density-and-flag-algebras/homomorphism-density-inequalities/reciprocal-grid-nonnegativity.md), the coordinate set is instead the reflection $1-S=\{1-x:x\in S\}$, and the input range starts at $k=6$.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of polynomial nonnegativity on the reciprocal grid](../../../GraphTheory/extremal-graph-theory/triangle-density-and-flag-algebras/homomorphism-density-inequalities/reciprocal-grid-nonnegativity.md)

## Sources

- Yaqiao Li, “Undecidability of Polynomial Inequalities in Subset Densities and Additive Energies”, in *Computing and Combinatorics (COCOON 2025)*, Lecture Notes in Computer Science, Springer, 2025, pp. 29–40, doi:10.1007/978-981-95-0218-9_3. Read as [arXiv:2505.07378v1](https://arxiv.org/abs/2505.07378v1), §3.2, p. 11, Lemma 6.
- For the other grid: Hamed Hatami and Serguei Norine, “Undecidability of linear inequalities in graph homomorphism densities”, *Journal of the American Mathematical Society* 24 (2011), 547–565. Read as [arXiv:1005.2382v3](https://arxiv.org/abs/1005.2382v3), §5, p. 11, Lemma 5.1.
