# Smooth four-ball slice genus of a knot

The smooth four-ball slice genus $g_4(K)$ of a smooth knot $K \subset S^3 = \partial B^4$ is the minimum genus of a compact connected oriented smoothly properly embedded surface $\Sigma \subset B^4$ bounding $K$, satisfying $0 \le g_4(K) \le g_3(K)$ and vanishing exactly when $K$ is smoothly slice.

Let $K \subset S^3 = \partial B^4$ (equivalently $K \subset \mathbb{R}^3 \times \{0\} = \partial(\mathbb{R}^3 \times [0, \infty))$) be a smooth oriented knot. A *smooth slice surface* for $K$ is a compact connected oriented $2$-dimensional smooth submanifold $\Sigma \subset B^4$ properly embedded in $B^4$ (meeting $\partial B^4 = S^3$ transversely along $\partial \Sigma = K$). The *smooth four-ball slice genus* (or *smooth four-genus*) of $K$ is

$$
g_4(K) = \min\bigl\{g(\Sigma) : \Sigma \subset B^4 \text{ is a smooth properly embedded oriented surface with } \partial \Sigma = K\bigr\} \in \mathbb{N}.
$$

Pushing the interior of any Seifert surface $F \subset S^3$ smoothly into $\operatorname{int}(B^4)$ produces a smooth slice surface of the same genus, proving $g_4(K)$ is well-defined and finite with $0 \le g_4(K) \le g_3(K)$. Furthermore:

1. $g_4(K) = 0$ if and only if $K$ is smoothly slice (bounds a smoothly properly embedded $2$-disk in $B^4$).
2. Removing a small open $4$-ball around an interior point of $\Sigma \subset B^4$ identifies smooth genus-$g$ slice surfaces for $K$ with smooth connected genus-$g$ cobordisms $U \to K$ in $S^3 \times [0, 1]$ from the unknot $U$ to $K$.
3. $g_4(K)$ is invariant under smooth ambient isotopy, orientation reversal, and mirror reflection ($g_4(\overline{K}) = g_4(K)$), and is subadditive under connected sum: $g_4(K_1 \# K_2) \le g_4(K_1) + g_4(K_2)$.

## Depends on

- [Oriented smooth knot](../knots-links-and-ambient-isotopy/knot.md)
- [Smoothly slice (smooth knot version)](../knots-links-and-ambient-isotopy/smoothly-slice.md)
- [Seifert surface, Seifert's algorithm, and three-ball Seifert genus](seifert-surface-and-three-genus.md)

## Proof depends on

- [Seifert surface, Seifert's algorithm, and three-ball Seifert genus](seifert-surface-and-three-genus.md)

## Sources

- W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer (1997), Chapter 8, pp. 78-83, [doi:10.1007/978-1-4612-0691-0](https://doi.org/10.1007/978-1-4612-0691-0).
- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 1, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
