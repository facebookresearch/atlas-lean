# Computable counts decide membership in an enumerable category of partitions

Let $\mathcal C$ be a category of partitions whose elements can be enumerated by a Turing machine. For nonnegative integers $k,\ell$, let $\mathcal C(k,\ell)$ be the finite set of its partitions with $k$ upper points and $\ell$ lower points. If a Turing machine computes $|\mathcal C(k,\ell)|$ on every input $(k,\ell)$, then a Turing machine decides, for any input partition $p$, whether $p\in\mathcal C$. A partition can be encoded by its two row sizes and the finite table recording which pairs of points share a block, with positions listed left to right in the upper row and then left to right in the lower row.

## Depends on

- [Categories of partitions](categories-of-partitions.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- N. Faroß and S. Volz, "Algorithmic problems in categories of partitions", Proceedings of ISSAC 2025, ACM (2025), doi:10.1145/3747199.3747543, arXiv:2502.05373v1, membership algorithm in the proof of Corollary 4.10, pp. 15–16.
