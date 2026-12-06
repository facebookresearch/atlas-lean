# Fréchet spaces as closed subspaces of countable products of Banach spaces

A real or complex Fréchet space $E$ is linearly homeomorphic to a closed linear subspace of a countable product of Banach spaces over the same field. The product carries the [product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md), not a supremum norm. No separability assumption is needed.

Choose a countable family of seminorms $(p_n)$ defining the topology of $E$. It separates points because $E$ is Hausdorff. For each $n$ form the normed space $Q_n=E/\ker p_n$, with $\|x+\ker p_n\|=p_n(x)$, and let $B_n$ be its **Banach completion**. Write $j_n:E\to B_n$ for the quotient map followed by the isometric inclusion. Then the required embedding is

$$
 J:E\longrightarrow\prod_n B_n,\qquad J(x)=(j_nx)_n.
$$

Indeed, $J$ is linear and injective: if all $j_nx$ vanish, so do all $p_n(x)$. Moreover

$$
 \|j_nx-j_ny\|=p_n(x-y).
$$

Thus imposing finitely many norm bounds on $J(x)-J(y)$ is exactly the same as imposing the corresponding seminorm bounds on $x-y$. The induced uniformity is the additive uniformity of $E$, so $J$ is a homeomorphism onto its image with the [subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md).

**Why the image is closed.** The product is metrizable, so a point $b$ of the closure is the limit of a sequence $J(x_k)$. For each $n$, $j_nx_k$ converges to $b_n$, hence is Cauchy. The displayed identity makes $(x_k)$ Cauchy in every defining seminorm. Completeness of $E$ for its additive uniformity gives a **single** $x\in E$ such that $p_n(x_k-x)\to0$ for every $n$. Uniqueness of limits in each $B_n$ gives $b_n=j_nx$ for all $n$. Thus $b=J(x)$. Density in each individual factor does not say the image is the whole product. For instance, choose the $p_n$ increasing (replace them by successive finite maxima). Then $p_n\le p_{n+1}$ gives a linear contraction $T_n:B_{n+1}\to B_n$ with $T_nj_{n+1}=j_n$, by extension from the dense normed quotient. The image consists exactly of the tuples satisfying $T_nb_{n+1}=b_n$: necessity follows from the identity; conversely, approximate $b_m$ by $j_mx$ to within $\varepsilon$. Applying the linking contractions shows that the same $x$ approximates every coordinate $b_n$ with $n\le m$ to within $\varepsilon$. The tuple is therefore in the closure of the image, which we have just proved closed.

The completions in the construction matter. For example, in $E=\ell^1$ take $p_1(x)=\|x\|_\infty$ and $p_n(x)=\|x\|_1$ for $n\ge2$. These seminorms define the Banach topology on $E$, but $Q_1$ is $\ell^1$ with the supremum norm. The finite truncations of $(1/k)_{k\ge1}$ are Cauchy for this norm and have no limit in $\ell^1$. Completeness of $E/\ker p_1$ with its quotient **topology from $E$** therefore cannot replace completion for its single-seminorm norm.

Conversely, a closed linear subspace of such a product is Fréchet: the coordinate norms induce a countable separating family of seminorms on the subspace, and the product is complete for the product uniformity, as are its closed subspaces.

## Depends on

- [Normed vector spaces](../../normed-spaces/normed-space.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

- [Complete uniform spaces](../../../../Topology/uniform-spaces/complete-space.md)

## Sources

- Dietmar Vogt, *Lectures on Fréchet spaces*, Wuppertal, summer 2000, [§1, local Banach spaces and Theorem 1.9, pp.5–6](https://www2.math.uni-wuppertal.de/~vogt/vorlesungen/fs.pdf#page=6). With increasing defining seminorms, the theorem identifies the diagonal image with the compatible tuples in the product of the completed local spaces. An arbitrary countable defining family can be made increasing by taking successive finite maxima.
- Frédéric Paulin, *Topologie, analyse et calcul différentiel*, ENS, 2008–2009, [§3.4, E.45(ii), p.116](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=116), with the [solution sketch, p.120](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=120). For an individual seminorm use the completed factor as above.
