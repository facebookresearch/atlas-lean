# Reduced product of abstract domains

The reduced product of two abstract domains combines their Cartesian product with the optimal reduction operator, eliminating pairs that represent the same concrete intersection.

Let $(C, \sqsubseteq)$, $(A_1, \le_1)$, and $(A_2, \le_2)$ be [complete lattices](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md), and let $(\alpha_1, \gamma_1)$ between $C$ and $A_1$ and $(\alpha_2, \gamma_2)$ between $C$ and $A_2$ be [Galois connections](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md).

1. **Cartesian product abstraction.** Equip $A_1 \times A_2$ with the componentwise order $(a_1, a_2) \le_\times (b_1, b_2) \iff a_1 \le_1 b_1 \land a_2 \le_2 b_2$. The product abstraction and concretization maps are

$$
\alpha_\times(c) = (\alpha_1(c),\, \alpha_2(c)), \qquad \gamma_\times(a_1, a_2) = \gamma_1(a_1) \sqcap_C \gamma_2(a_2).
$$

2. **Optimal reduction operator.** Define $\rho : A_1 \times A_2 \to A_1 \times A_2$ by

$$
\rho(a_1, a_2) = \bigsqcap_{A_1 \times A_2} \bigl\{ (b_1, b_2) \in A_1 \times A_2 \mid \gamma_\times(a_1, a_2) \sqsubseteq \gamma_\times(b_1, b_2) \bigr\} = \bigl(\alpha_1(\gamma_\times(a_1, a_2)),\, \alpha_2(\gamma_\times(a_1, a_2))\bigr).
$$

3. **Reduced product.** The *reduced product* of $A_1$ and $A_2$ is the image

$$
A_1 \otimes A_2 = \rho(A_1 \times A_2) = \bigl\{ (a_1, a_2) \in A_1 \times A_2 \mid \rho(a_1, a_2) = (a_1, a_2) \bigr\},
$$

ordered by the restriction of $\le_\times$. The construction extends verbatim to any indexed family $\{(A_i, \alpha_i, \gamma_i)\}_{i \in I}$ of Galois connections over $C$, with $\gamma_\times((a_i)_{i \in I}) = \bigsqcap_{i \in I} \gamma_i(a_i)$.

## Depends on

- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [Sound, optimal and complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)

## Proof depends on

- [Sound, optimal and complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)

## Sources

- P. Cousot and R. Cousot, "Systematic design of program analysis frameworks", *Proceedings of the 6th ACM POPL*, 1979, pp. 269–282, Section 10.1, <https://doi.org/10.1145/567752.567778>
- P. Cousot, *Principles of Abstract Interpretation*, MIT Press, 2021, Part V
