# Day's fixed-point theorem for amenable groups

A discrete group $G$ admits a left-invariant mean if and only if every continuous affine action of $G$ on a nonempty compact convex subset of a locally convex Hausdorff topological vector space has a global fixed point.

**Theorem (Day, 1961).** Let $G$ be a discrete group. Then $G$ admits a left-invariant mean if and only if for every locally convex Hausdorff real topological vector space $E$, every nonempty compact convex subset $K \subseteq E$, and every action of $G$ on $K$ by continuous affine transformations, there exists a point $x \in K$ with $g \cdot x = x$ for all $g \in G$.

**Proof outline.** ($\Leftarrow$) The set $K \subseteq \ell^\infty(G, \mathbb{R})'$ of all means on $G$ is nonempty (containing point evaluations), convex, and weak-$*$ compact by the Banach–Alaoglu theorem; the contragredient left action of $G$ on $K$ is weak-$*$ continuous and affine, so a global fixed point in $K$ is precisely a left-invariant mean. ($\Rightarrow$) Given a left-invariant mean $m$ on $G$ and a continuous affine action $G \curvearrowright K$, pick $x_0 \in K$. Because finitely supported probability measures on $G$ are weak-$*$ dense in the space of means, choose a net $(\mu_\alpha)$ of finitely supported probability measures on $G$ converging weak-$*$ to $m$, and define $x_\alpha = \sum_{g \in G} \mu_\alpha(g)\,(g \cdot x_0) \in K$. By compactness of $K$, pass to a convergent subnet $x_\beta \to x \in K$. For every $\lambda \in E'$ and every $h \in G$, continuity and affinity of $h$ give

$$
\lambda(h \cdot x) = \lim_\beta \sum_{g \in G} \mu_\beta(g)\,\lambda(hg \cdot x_0) = m(h^{-1} \cdot f_\lambda) = m(f_\lambda) = \lambda(x)
$$

where $f_\lambda(g) = \lambda(g \cdot x_0)$. Since $E'$ separates points of $E$, $h \cdot x = x$ for all $h \in G$.

## Depends on

- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Action of a monoid or a group on a set](../../../permutation-groups/group-actions/group-action.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Banach–Alaoglu–Bourbaki theorem](../../../../Analysis/banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)
- [Hahn–Banach extension of a linear functional dominated by a sublinear functional](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-real-sublinear.md)

## Sources

- Mahlon M. Day, *Fixed-point theorems for compact convex sets*, Illinois J. Math. 5 (1961), 585–590, [DOI 10.1215/ijm/1255631582](https://doi.org/10.1215/ijm/1255631582), Theorem 1.
- Alan L. T. Paterson, *Amenability*, Mathematical Surveys and Monographs, vol. 29, American Mathematical Society (1988), [DOI 10.1090/surv/029](https://doi.org/10.1090/surv/029), Chapter 2, Theorem 2.24.
