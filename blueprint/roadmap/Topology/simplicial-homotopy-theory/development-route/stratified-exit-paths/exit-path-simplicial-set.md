# Exit-path simplicial set

For any $P$-stratified topological space $s\colon X\to P$, its exit-path simplicial set is

$$\operatorname{Sing}_P(X)=\operatorname{Sing}(X)\times_{\operatorname{Sing}(P)} N(P).$$

The two maps to $\operatorname{Sing}(P)$ are induced by $s$ and adjoint to the stratification $\pi_P\colon |N(P)|\to P$, respectively. Thus an $n$-simplex is a continuous map $\sigma\colon|\Delta^n|\to X$ together with a chain $p_0\leq\cdots\leq p_n$ such that $s(\sigma(t))=p_i$ for $i=\max\{j:t_j>0\}$. The chain is forced by the images of the vertices, so projection to $\operatorname{Sing}(X)$ exhibits this as a simplicial subset. Projection to $N(P)$ records the chain. Continuous maps over $P$ act by postcomposition on $\sigma$ and leave the chain unchanged. No horn-filling assertion is part of this definition.

## Depends on

- [Poset-stratified topological space](poset-stratified-space.md)
- [Stratified geometric realization](stratified-geometric-realization.md)
- [Nerve of a category](../../nerve-of-category.md)
- [Simplicial set](../../simplicial-set.md)

## Sources

- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Annales scientifiques de l'École normale supérieure 57 (2024), 351–384, Recollection 1.2.6.
- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Definition A.6.2 and Remark A.6.3.
