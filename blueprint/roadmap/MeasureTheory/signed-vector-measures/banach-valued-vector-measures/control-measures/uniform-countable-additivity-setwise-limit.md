# Uniform countable additivity preserves scalar setwise limits

Let \(\lambda_n\in\operatorname{ca}_{\mathrm{BV}}(\Sigma;\mathbb R)\) have a common finite total-variation bound, and suppose \(\lambda_n(A)\to\lambda(A)\) for every \(A\in\Sigma\). Assume that for each measurable \(A_j\downarrow\varnothing\), \(\sup_n|\lambda_n(A_j)|\to0\). Then \(\lambda\) is countably additive and has total variation at most the common bound.

## Proof outline

Finite additivity passes to the limit. The uniform decreasing-set estimate makes \(\lambda(A_j)\to0\), For a disjoint sequence use the decreasing measurable tail unions: finite additivity expresses the full union as a finite prefix plus the tail, whose mass tends to zero. This gives countable additivity. For each finite measurable partition, pass the limit through the finite sum of absolute values; take the supremum to bound variation.

## Depends on

- [The normed space of finite-variation vector measures](../variation-norm-spaces/bounded-variation-measure-space.md)
- [Total variation of a Banach-valued measure](../measure-variation/total-variation.md)

## Proof depends on

- [Vector-valued countably additive measures](../measure-variation/vector-measure.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). The sufficiency proof of Theorem 1.3, pp. 291–292; its setwise-limit countable-additivity step made explicit.
