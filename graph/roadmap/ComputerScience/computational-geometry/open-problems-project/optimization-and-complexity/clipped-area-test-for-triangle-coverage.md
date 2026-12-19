# Testing triangle coverage by clipped area

Let $T$ be a closed planar triangle of positive area, and let $U$ be the union of finitely many closed filled planar triangles. The triangles cover $T$ if and only if their union **inside** $T$ has the area of $T$:

$$
T\subseteq U \quad\Longleftrightarrow\quad
\operatorname{area}(U\cap T)=\operatorname{area}(T).
$$

## Depends on

- [The triangle union area problem](triangle-union-area.md).

## Proof depends on

None.

## Sources

- A. Gajentaan and M. H. Overmars, [On a class of $O(n^2)$ problems in computational geometry](https://doi.org/10.1016/0925-7721%2895%2900022-2), *Computational Geometry* 5 (1995), §6.2, p. 175: the restriction to the target triangle in the proof of Theorem 6.3 and the area comparison in the proof of Theorem 6.5.
