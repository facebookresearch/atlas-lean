# A compact operator has closed range if and only if it has finite rank

A compact bounded linear operator between Banach spaces has closed range if and only if its range is finite-dimensional; consequently, any compact operator with infinite-dimensional range gives an ill-posed linear equation.

**Theorem.** Let $X$ and $Y$ be Banach spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let $T : X \to Y$ be a compact bounded linear operator. Then $\operatorname{range}(T)$ is closed in $Y$ if and only if $\dim_{\mathbb{K}} \operatorname{range}(T) < \infty$.

**Corollary (Ill-posedness of compact equations).** If $T : H_1 \to H_2$ is a compact linear operator between Hilbert spaces whose range is infinite-dimensional, then $\operatorname{range}(T)$ is not closed in $H_2$, the inverse $(T|_{(\ker T)^\perp})^{-1} : \operatorname{range}(T) \to (\ker T)^\perp$ is unbounded, and $T x = y$ is [ill-posed in the sense of Hadamard](hadamard-well-posed-operator-equation.md).

**Proof sketch.** Every finite-dimensional linear subspace of a normed space is closed. Conversely, suppose $R = \operatorname{range}(T)$ is closed in $Y$, so $R$ is itself a Banach space. Viewing $T$ as a surjective bounded linear map $X \to R$, the [open mapping theorem](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/open-mapping-theorem-banach.md) implies that $T(B_X(0, 1))$ contains an open ball $B_R(0, r)$ for some $r > 0$. Since $T$ is compact, $\overline{T(B_X(0, 1))}$ is compact in $Y$ and hence in $R$. Thus the closed ball $\overline{B}_R(0, r)$ is compact, so $R$ is finite-dimensional by Riesz's lemma.

## Depends on

- [Hadamard well-posedness and ill-posedness of operator equations](hadamard-well-posed-operator-equation.md)

## Proof depends on

- [Open mapping theorem for Banach spaces](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/open-mapping-theorem-banach.md)
- [Restriction to the orthogonal complement of the kernel keeps the range](../../closed-range-theorem/range-comp-subtype-l-orthogonal-compleme.md)
- [Restriction to the orthogonal complement of the kernel is injective](../../closed-range-theorem/injective-comp-subtype-l-orthogonal-comp.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 2.1.
- R. Kress, [*Linear Integral Equations*](https://doi.org/10.1007/978-1-4614-9593-2), 3rd ed., Applied Mathematical Sciences 82, Springer, 2014: Section 15.1.
