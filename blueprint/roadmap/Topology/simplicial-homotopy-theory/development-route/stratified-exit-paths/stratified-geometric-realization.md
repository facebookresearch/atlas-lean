# Stratified geometric realization

Let $P$ be a poset. There is a continuous map $\pi_P\colon |N(P)|\to P$, with the upper Alexandroff topology on the target. On the simplex labelled by a chain $p_0\leq\cdots\leq p_n$, it sends barycentric coordinates $(t_0,\ldots,t_n)$ to $p_i$ for $i=\max\{j:t_j>0\}$. This is compatible with the identifications in the geometric realization: applying an order-preserving map to the indices sends the largest index of the support to the largest index of the image support. For an upper set $U$, the inverse image on each simplex is where the sum of coordinates with labels in $U$ is strictly positive, so the map is continuous.

For a simplicial set $K\to N(P)$, the *stratified geometric realization* $|K|_P$ is $|K|\to |N(P)|\xrightarrow{\pi_P}P$, with morphisms induced by ordinary realization. Realization here is the ordinary geometric realization of simplicial sets, before applying the displayed stratification.

## Depends on

- [Poset-stratified topological space](poset-stratified-space.md)
- [Nerve of a category](../../nerve-of-category.md)
- [Simplicial set](../../simplicial-set.md)

## Sources

- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Annales scientifiques de l'École normale supérieure 57 (2024), 351–384, Recollection 1.2.6.
- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Remark A.6.3, for the equivalent simplex-wise formula.
