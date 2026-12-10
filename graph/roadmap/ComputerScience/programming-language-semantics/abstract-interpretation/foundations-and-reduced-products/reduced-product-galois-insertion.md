# Reduced product forms a Galois insertion

The optimal reduction operator on a Cartesian product of abstract domains is a concretization-preserving lower closure operator, and its image forms a Galois insertion that is the coarsest abstraction refining both factor domains.

Let $(\alpha_1, \gamma_1)$ between $C$ and $A_1$ and $(\alpha_2, \gamma_2)$ between $C$ and $A_2$ be Galois connections between complete lattices, and let $(\alpha_\times, \gamma_\times)$, $\rho$, and $A_1 \otimes A_2$ be the [reduced product](reduced-product-of-abstract-domains.md). Then:

1. **Cartesian Galois connection.** $(\alpha_\times, \gamma_\times)$ is a Galois connection between $C$ and $A_1 \times A_2$: for all $c \in C$ and $(a_1, a_2) \in A_1 \times A_2$, $\alpha_\times(c) \le_\times (a_1, a_2) \iff c \sqsubseteq \gamma_\times(a_1, a_2)$.
2. **Lower closure and exact concretization.** $\rho = \alpha_\times \circ \gamma_\times$ is monotone, reductive ($\rho(a_1, a_2) \le_\times (a_1, a_2)$), and idempotent ($\rho(\rho(a_1, a_2)) = \rho(a_1, a_2)$), and preserves concretization: $\gamma_\times(\rho(a_1, a_2)) = \gamma_\times(a_1, a_2)$.
3. **Galois insertion and complete-lattice structure.** Because $\rho$ is a lower closure operator on $A_1 \times A_2$, its image $A_1 \otimes A_2 = \rho(A_1 \times A_2)$ is closed under arbitrary joins in $A_1 \times A_2$ and forms a complete lattice with join inherited from $A_1 \times A_2$ and meet given by $\rho\bigl(\bigsqcap_{A_1 \times A_2} S\bigr)$ for $S \subseteq A_1 \otimes A_2$. The restriction $(\alpha_\times, \gamma_\times|_{A_1 \otimes A_2})$ is a Galois insertion between $C$ and $A_1 \otimes A_2$ ($\alpha_\times(\gamma_\times(a)) = a$ for all $a \in A_1 \otimes A_2$). Its induced upper closure operator $\gamma_\times \circ \alpha_\times$ on $C$ is the meet $(\gamma_1 \circ \alpha_1) \sqcap (\gamma_2 \circ \alpha_2)$ in the lattice of upper closure operators on $C$, making $A_1 \otimes A_2$ the coarsest abstraction refining both $A_1$ and $A_2$.

## Depends on

- [Reduced product of abstract domains](reduced-product-of-abstract-domains.md)

## Proof depends on

- [Reduced product of abstract domains](reduced-product-of-abstract-domains.md)
- [Sound, optimal and complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)

## Sources

- P. Cousot and R. Cousot, "Systematic design of program analysis frameworks", *Proceedings of the 6th ACM POPL*, 1979, pp. 269–282, Section 10.1, <https://doi.org/10.1145/567752.567778>
- P. Cousot, *Principles of Abstract Interpretation*, MIT Press, 2021
