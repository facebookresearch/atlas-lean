# Strict convexity of the BHV Fréchet variance

This page concerns the Fréchet variance function of a finite set of trees in Billera–Holmes–Vogtmann (BHV) tree space. It asks how this function behaves along geodesics, and what that means for its minimizer, the Fréchet mean.

Let $\mathcal{T}_n$ be BHV tree space with [geodesic metric](../../inference-and-comparison/tree-space-and-likelihood-supertrees/tree-space/bhv-distance.md) $d$ and let $T^1,\dots,T^r \in \mathcal{T}_n$.

The **Fréchet variance function** and **mean** are

$$
S(X) = \frac1r \sum_{\ell=1}^r d(X,T^\ell)^2, \qquad \overline{T} = \arg\min_{X \in \mathcal{T}_n} S(X).
$$

$S$ is **strictly convex along geodesics** when, for every geodesic $\gamma:[0,1]\to\mathcal{T}_n$ between two distinct points, the function $t \mapsto S(\gamma(t))$ is strictly convex on $[0,1]$.

**Proposition.** $S$ is strictly convex along geodesics of $\mathcal{T}_n$; consequently the mean $\overline{T}$ exists, is unique, and is the unique local minimum of $S$.

## Depends on

- [Bhv Distance](../../inference-and-comparison/tree-space-and-likelihood-supertrees/tree-space/bhv-distance.md)

## Proof depends on

- [The space of phylogenetic trees is CAT(0)](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)

## Sources

- Ezra Miller, Megan Owen, J. Scott Provan, "Polyhedral computational geometry for averaging metric phylogenetic trees", arXiv:1211.7046 (revised version); Advances in Applied Mathematics (2015). Section 1.1 (tree space $\mathcal T_n$), Section 2 (the mean and variance $S$), Proposition 2.1. <https://doi.org/10.48550/arXiv.1211.7046>. Published version: Advances in Applied Mathematics 68 (2015), 51–91, <https://doi.org/10.1016/j.aam.2015.04.002>; the locator above refers to the arXiv version.
