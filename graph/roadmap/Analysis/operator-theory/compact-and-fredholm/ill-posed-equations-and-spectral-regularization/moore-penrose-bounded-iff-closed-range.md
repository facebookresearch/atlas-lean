# Boundedness of the Moore–Penrose inverse is equivalent to closed range

The Moore–Penrose generalized inverse $T^\dagger$ of a bounded linear operator $T : H_1 \to H_2$ between Hilbert spaces has closed graph and is bounded on $\mathcal{D}(T^\dagger)$ if and only if $\operatorname{range}(T)$ is closed in $H_2$.

**Theorem.** Let $T : H_1 \to H_2$ be a bounded linear operator between Hilbert spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$.

1. The graph $\{(y, T^\dagger y) : y \in \mathcal{D}(T^\dagger)\}$ is closed in $H_2 \times H_1$.
2. The following statements are equivalent:
   - $\operatorname{range}(T)$ is closed in $H_2$;
   - $\mathcal{D}(T^\dagger) = H_2$;
   - $T^\dagger : \mathcal{D}(T^\dagger) \to H_1$ is bounded (equivalently, continuous).
3. In particular, if $T$ is compact with infinite-dimensional range, then $\mathcal{D}(T^\dagger)$ is a proper dense subspace of $H_2$ and $T^\dagger$ is unbounded.

**Proof sketch.** If $y_n \in \mathcal{D}(T^\dagger)$ satisfies $y_n \to y$ and $x_n = T^\dagger y_n \to x$, then $x \in (\ker T)^\perp$ (which is closed) and $Q y_n = T x_n \to T x$, while $Q y_n \to Q y$, so $Q y = T x \in \operatorname{range}(T)$, hence $y \in \mathcal{D}(T^\dagger)$ and $x = T^\dagger y$; this proves closedness of the graph. If $\operatorname{range}(T)$ is closed, then $\mathcal{D}(T^\dagger) = H_2$ and the closed graph theorem gives boundedness of $T^\dagger$. Conversely, if $T^\dagger$ is bounded on $\mathcal{D}(T^\dagger)$, its closed graph forces $\mathcal{D}(T^\dagger)$ to be closed, and since $\mathcal{D}(T^\dagger)$ is dense, $\mathcal{D}(T^\dagger) = H_2$ and $\operatorname{range}(T)$ is closed. Part (3) follows immediately from the compact closed-range theorem.

## Depends on

- [Moore–Penrose generalized inverse of a bounded linear operator](moore-penrose-generalized-inverse.md)
- [A compact operator has closed range if and only if it has finite rank](compact-operator-closed-range-finite-rank.md)

## Proof depends on

- [Moore–Penrose generalized inverse of a bounded linear operator](moore-penrose-generalized-inverse.md)
- [A compact operator has closed range if and only if it has finite rank](compact-operator-closed-range-finite-rank.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 2.1, Proposition 2.4 and Corollary 2.6 (pp. 34–35).
