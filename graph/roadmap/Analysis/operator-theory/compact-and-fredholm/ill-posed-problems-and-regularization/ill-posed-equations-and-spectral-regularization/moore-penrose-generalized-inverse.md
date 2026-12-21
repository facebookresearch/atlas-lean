# Moore–Penrose generalized inverse of a bounded linear operator

For a bounded linear operator $T : H_1 \to H_2$ between Hilbert spaces, the Moore–Penrose generalized inverse $T^\dagger$ is the unique linear extension of $(T|_{(\ker T)^\perp})^{-1}$ to $\operatorname{range}(T) \oplus \operatorname{range}(T)^\perp$ vanishing on $\operatorname{range}(T)^\perp$.

Let $H_1$ and $H_2$ be Hilbert spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let $T : H_1 \to H_2$ be a bounded linear operator. The restriction

$$
\widetilde{T} := T|_{(\ker T)^\perp} : (\ker T)^\perp \to \operatorname{range}(T)
$$

is a linear bijection. Define the **domain** of the Moore–Penrose generalized inverse by

$$
\mathcal{D}(T^\dagger) := \operatorname{range}(T) \oplus \operatorname{range}(T)^\perp \subseteq H_2,
$$

which is a dense linear subspace of $H_2$ (since $\overline{\operatorname{range}(T)} \oplus \operatorname{range}(T)^\perp = H_2$). The **Moore–Penrose generalized inverse** $T^\dagger : \mathcal{D}(T^\dagger) \to H_1$ is the unique linear operator such that

$$
T^\dagger(y_1 + y_2) = \widetilde{T}^{-1}(y_1) \qquad \bigl(y_1 \in \operatorname{range}(T),\ y_2 \in \operatorname{range}(T)^\perp\bigr).
$$

Equivalently, $\operatorname{range}(T^\dagger) = (\ker T)^\perp$, $\ker(T^\dagger) = \operatorname{range}(T)^\perp$, and $T^\dagger y = \widetilde{T}^{-1}(Q y)$ for every $y \in \mathcal{D}(T^\dagger)$, where $Q : H_2 \to \overline{\operatorname{range}(T)}$ is the orthogonal projection.

## Depends on

- [Restriction to the orthogonal complement of the kernel keeps the range](../../closed-range-theorem/range-comp-subtype-l-orthogonal-compleme.md)
- [Restriction to the orthogonal complement of the kernel is injective](../../closed-range-theorem/injective-comp-subtype-l-orthogonal-comp.md)

## Proof depends on

- [Restriction to the orthogonal complement of the kernel keeps the range](../../closed-range-theorem/range-comp-subtype-l-orthogonal-compleme.md)
- [Restriction to the orthogonal complement of the kernel is injective](../../closed-range-theorem/injective-comp-subtype-l-orthogonal-comp.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 2.1.
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Springer, 2021: Chapter 2.
