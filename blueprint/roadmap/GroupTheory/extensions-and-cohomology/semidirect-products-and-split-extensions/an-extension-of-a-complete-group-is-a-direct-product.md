# An extension with complete kernel is a direct product

Let $E$ be a group and $N$ a normal subgroup of $E$ that is complete: $Z(N) = 1$ and every automorphism of $N$ is inner. Let $C = C_E(N) = \{g \in E : gn = ng \text{ for all } n \in N\}$ be the centralizer of $N$. Then $C$ is normal in $E$, $N \cap C = 1$ and $NC = E$, so $E$ is the internal direct product of $N$ and $C$. In particular the extension $1 \to N \to E \to E/N \to 1$ splits.

## Depends on

- [Recognition of a group as the direct product of two normal subgroups](../../group-basics/products-and-standard-examples/internal-direct-product-criterion.md), for the internal direct product

- [Complete group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/complete-group.md), for complete groups
- [Normal subgroup](../../group-basics/normal-subgroup.md), for normality of $N$ and $C$
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md), for $E/N$
- [Group extension](group-extension.md), for the extension $1 \to N \to E \to E/N \to 1$
- [Splitting of a group extension](splitting-of-a-group-extension.md), for the splitting
- [Centralizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md), for $C = C_E(N)$

## Proof depends on

- [Complete group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/complete-group.md), since conjugation by $g \in E$ restricts to an inner automorphism $i_\gamma$ of $N$, so $\gamma^{-1} g \in C$, and $N \cap C \le Z(N) = 1$
- [Conjugation homomorphism from a group to its automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md), for inner automorphisms
- [Recognition of a group as the direct product of two normal subgroups](../../group-basics/products-and-standard-examples/internal-direct-product-criterion.md), to recognize $E$ as the direct product of the normal subgroups $N$ and $C$ (Milne checks Proposition 1.51)

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Proposition 3.22, p. 51.
