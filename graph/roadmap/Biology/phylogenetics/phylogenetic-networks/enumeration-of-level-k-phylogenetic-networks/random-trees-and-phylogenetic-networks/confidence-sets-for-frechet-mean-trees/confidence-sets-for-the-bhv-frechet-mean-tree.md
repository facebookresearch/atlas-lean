# Central limit theorem for the Fréchet mean in BHV tree space

Let $\mathcal T_m$ be Billera–Holmes–Vogtmann (BHV) space of metric phylogenetic trees, a CAT(0) space made of Euclidean orthants, one per tree topology, with geodesic distance $d$. For a distribution $F$ on $\mathcal T_m$, the **Fréchet function** is $G(u) = \int d(q,u)^2\, F(dq)$ and the **Fréchet mean** is $T^* = \arg\min_u G(u)$. For a base tree $T^\circ$ in a top-dimensional orthant, the log map $\log_{T^\circ}(T) = d(T^\circ, T)\,v_{T^\circ}(T) \in \mathbb R^m$ records the length $d(T^\circ,T)$ and the unit initial direction $v_{T^\circ}(T)$ of the geodesic from $T^\circ$ to $T$, and the **modified log map** used below is its translate

$$\Phi_{T^\circ}(T) = \log_{T^\circ}(T) + t^\circ,$$

where $t^\circ \in \mathbb R^m$ is the vector of internal edge lengths of $T^\circ$; the components are ordered by the convention of Barden, Le and Owen that matches edges across neighbouring topologies. Thus $\Phi_{T^\circ}(T^\circ) = t^\circ$, and for $T$ in the orthant of $T^\circ$, $\Phi_{T^\circ}(T)$ is the vector of internal edge lengths of $T$.

**Theorem (central limit theorem).** Let $T_1,\dots,T_n$ be i.i.d. from $F$ with finite Fréchet function. Suppose the Fréchet mean $T^*$ lies in a top-dimensional stratum and $F(D_{T^*}) = 0$. Here the maximal cells with respect to $T^*$ are the top-dimensional polyhedra of the subdivision of $\mathcal T_m$ in which each polyhedron is the closure of the set of trees $T$ on which $\log_{T^*}(T)$ has one fixed algebraic form, and $D_{T^*}$ is the set of trees lying on the boundaries of these cells. For $T \notin D_{T^*}$, let $M_{T^*}(T)$ be the $m \times m$ matrix of the derivative of $T^\circ \mapsto \Phi_{T^\circ}(T)$ at $T^\circ = T^*$, with vectors written as rows: $\Phi_{T^\circ}(T) - \Phi_{T^*}(T) = (t^\circ - t^*)\,M_{T^*}(T) + o(\lVert t^\circ - t^* \rVert)$ as $T^\circ \to T^*$ in the stratum of $T^*$, where $t^*$ is the vector of internal edge lengths of $T^*$. Suppose that the matrix $A = \big(I - \mathbb E[M_{T^*}(T_1)]\big)^{-1}$ exists. Almost surely the sample mean is in the stratum of $T^*$ for all sufficiently large $n$; the coordinates in the display use the same edge order in that stratum. Then the sample Fréchet mean $\hat T_n$ satisfies

$$
\sqrt n\,\big(\Phi_{\hat T_n}(\hat T_n) - \Phi_{T^*}(T^*)\big) \xrightarrow{\mathcal D} \mathcal N(0, A^\top V A),
$$

where $V$ is the covariance matrix of $\Phi_{T^*}(T_1)$.

**Proposition (consistency of the estimated log map).** If $T^*$ is not on an orthant boundary and $\int d(\mathbf 0, T)^2\, dF(T) < \infty$, where $\mathbf 0$ is the star tree, then for every fixed $t$, $\Phi_{\hat T_n}(t) \to \Phi_{T^*}(t)$ almost surely as $n \to \infty$.

## Depends on

- [The space of phylogenetic trees is CAT(0)](../../../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)

## Expansion

The top-dimensional stratum gives Euclidean coordinates near $T^*$. The Fréchet mean condition is $\mathbb E[\Phi_{T^*}(T)]=\Phi_{T^*}(T^*)$ (Barden, Le and Owen, Lemma 3). The limiting covariance accounts for the dependence of the modified log map on its base tree (Theorem 2).

## Remarks

The source's claims beyond the statement above. For $0<\alpha<1$ and $n>m$, when the sample mean is in a top-dimensional stratum and the sample covariance $S$ is invertible, Willis's Eq. (4) proposes the following region at nominal level $1-\alpha$ (arXiv:1607.08288v2, §§3.3–5 and 8). In this display, the projected vectors are written as columns. With $\bar\Phi = \frac1n\sum_i \Phi_{\hat T_n}(T_i)$ and $S$ the sample covariance of the $\Phi_{\hat T_n}(T_i)$,

$$
\mathcal C = \Big\{ T_0 \in \mathcal T_m : \big(\bar\Phi - \Phi_{\hat T_n}(T_0)\big)^\top S^{-1}\big(\bar\Phi - \Phi_{\hat T_n}(T_0)\big) < \frac{m(n-1)}{n(n-m)}\, F_{m, n-m}(1 - \alpha) \Big\}.
$$

Willis reports simulated coverage in §5 and notes that the region can span multiple orthants in §8. The paper does not establish nominal asymptotic coverage for this region.

## Sources

- Amy Willis, "Confidence Sets for Phylogenetic Trees", Journal of the American Statistical Association 114 (2019), 235–244, <https://doi.org/10.1080/01621459.2017.1395342>. Published version of arXiv:1607.08288, cited next; locators there refer to the arXiv version.
- Amy Willis, "Confidence sets for phylogenetic trees", arXiv (2016). Theorem 1 (due to Barden, Le and Owen), Proposition 1, Section 4 (procedure). <https://doi.org/10.48550/arXiv.1607.08288>
- D. Barden, H. Le and M. Owen, "Limiting behaviour of Fréchet means in the space of phylogenetic trees", Annals of the Institute of Statistical Mathematics 70 (2018), 99–129, <https://doi.org/10.1007/s10463-016-0582-9>; read in arXiv:1409.7602v3, Definition 2, Lemma 4 (the matrix $M_{T^*}(T)$ of Eq. (11)) and Theorem 2.
