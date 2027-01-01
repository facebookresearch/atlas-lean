# BHV variance formula on multivistal cells

This page concerns how the Fréchet variance function of a finite set of trees in BHV tree space can be written on the cells where the geodesics to all the sample trees keep one combinatorial type. It uses squared edge lengths as coordinates.

Let $\mathcal{T}_n$ be BHV tree space with [geodesic metric](../../inference-and-comparison/tree-space-and-likelihood-supertrees/tree-space/bhv-distance.md) $d$ and let $T^1,\dots,T^r \in \mathcal{T}_n$.

The **Fréchet variance function** is

$$
S(X) = \frac1r \sum_{\ell=1}^r d(X,T^\ell)^2.
$$

For a set $A$ of edges of a tree $X$, write $\|A\| = \sqrt{\sum_{e \in A} |e|_X^2}$, where $|e|_X$ is the length of $e$ in $X$. Let $C$ be the set of edges common to $X$ and a tree $T$. The geodesic from $X$ to $T$ has a **support** $(\mathcal{A},\mathcal{B})$. This is a pair of sequences: $\mathcal{A} = (A_1,\dots,A_k)$ of sets of edges of $X$ not in $C$ and $\mathcal{B} = (B_1,\dots,B_k)$ of sets of edges of $T$ not in $C$, with $\|B_i\|$ taken with the lengths in $T$. The support fixes the sequence of orthants that the geodesic passes through, and

$$
d(X,T)^2 = \sum_{i=1}^k \big(\|A_i\|+\|B_i\|\big)^2 + \sum_{e \in C} \big(|e|_X-|e|_T\big)^2.
$$

Take an orthant $\mathcal{O}$ and supports $(\mathcal{A}^\ell,\mathcal{B}^\ell)$ for $\ell = 1,\dots,r$. The **premultivistal cell** they define is the set of $X \in \mathcal{O}$ whose geodesic to $T^\ell$ has support $(\mathcal{A}^\ell,\mathcal{B}^\ell)$ for every $\ell$. The [squaring map](square.md) sends a tree with edge lengths $x_e$ to the point with coordinates $\xi_e = x_e^2$. These coordinates are the **squared edge lengths**. A **multivistal cell** for $\{T^1,\dots,T^r\}$ is the image of a premultivistal cell under the squaring map. Main's [Multivistal Cells](multivistal-cells.md) page defines related cells from vistal cells, and [Vistal polyhedral subdivision of BHV tree space](vistal-polyhedral-subdivision-of-bhv-tree-space.md) shows that those form a polyhedral subdivision of the [squared tree space](squared-tree-space.md). Main proves no equality with the cells defined here. A formula is **$C^\infty$** when it is infinitely differentiable in the variables $\xi_e$.

**Theorem.** On each multivistal cell for $\{T^1,\dots,T^r\}$, $S$ has a fixed $C^\infty$ algebraic formula in the squared edge lengths.

## Remarks

The source's claims beyond the statement above. The source uses the multivistal subdivision for two iterative methods converging to the mean, one based on Sturm's law of large numbers and a descent method (Abstract; Algorithms 2.5 and 4.4).

## Depends on

- [Bhv Distance](../../inference-and-comparison/tree-space-and-likelihood-supertrees/tree-space/bhv-distance.md)
- [Square](square.md)
- [Squared Tree Space](squared-tree-space.md)

## Proof depends on

- [Polynomial-time geodesics in tree space (Owen–Provan)](../../inference-and-comparison/phylogenetic-network-identifiability-and-geometry/polynomial-time-geodesics-in-bhv-tree-space-owen-provan-gtp-algorithm.md)

## Expansion

A source check of this page's definitional clauses against Miller–Owen–Provan (arXiv:1211.7046): the geodesic support $(\mathcal{A},\mathcal{B})$ and the distance formula for it (Section 1.2, Theorem 1.2 and eq. (4); eq. (6) in Section 2.1), the premultivistal and multivistal cells (Section 3.5, Definition 3.33), the squaring map and squared edge lengths (Section 3, Definition 3.4), and the Remark's description of the two iterative methods (Abstract; Algorithms 2.5 and 4.4). A good expansion confirms each clause at its locator, or corrects it, before the page is marked ready.

## Sources

- Ezra Miller, Megan Owen, J. Scott Provan, "Polyhedral computational geometry for averaging metric phylogenetic trees", arXiv:1211.7046v2; Advances in Applied Mathematics (2015). Section 1.1 (tree space $\mathcal T_n$), Section 1.2, Theorem 1.2 and eq. (4) (geodesics and their length), Section 2 (the mean and variance $S$), Abstract; Section 3.5, Definition 3.33 (multivistal cells); the squared variance formula in Section 4.1; Algorithms 2.5 and 4.4. <https://doi.org/10.48550/arXiv.1211.7046>. Published version: Advances in Applied Mathematics 68 (2015), 51–91, <https://doi.org/10.1016/j.aam.2015.04.002>; the locators above refer to the arXiv version.
