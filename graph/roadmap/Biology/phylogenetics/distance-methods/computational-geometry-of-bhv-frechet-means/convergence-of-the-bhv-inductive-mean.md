# Convergence of the BHV inductive mean

This page concerns Sturm's inductive mean. This is a random sequence of trees in BHV tree space, built by steps along geodesics toward trees sampled from a finite set. The question is what this sequence converges to.

Let $\mathcal{T}_n$ be BHV tree space with [geodesic metric](../../inference-and-comparison/tree-space-and-likelihood-supertrees/tree-space/bhv-distance.md) $d$ and let $T^1,\dots,T^r \in \mathcal{T}_n$.

The **Fréchet variance function** and **mean** are

$$
S(X) = \frac1r \sum_{\ell=1}^r d(X,T^\ell)^2, \qquad \overline{T} = \arg\min_{X \in \mathcal{T}_n} S(X).
$$

The geodesic from $Y$ to $Z$ is parametrized as $\gamma:[0,1]\to\mathcal{T}_n$ with $\gamma(0)=Y$, $\gamma(1)=Z$ and $d(\gamma(t),\gamma(t')) = |t-t'|\,d(Y,Z)$. The point at fraction $t$ along it is $\gamma(t)$. The points $\mu_1,\mu_2,\dots$ below are the **inductive mean values**. "Almost surely" means with probability $1$.

**Theorem.** Let $X^1,X^2,\dots$ be drawn independently and uniformly from $\{T^1,\dots,T^r\}$. Set $\mu_1 = X^1$ and let $\mu_\ell$ be the point at fraction $1/\ell$ along the geodesic from $\mu_{\ell-1}$ to $X^\ell$. Then $\mu_\ell \to \overline{T}$ almost surely.

## Remarks

The source's claims beyond the statement above. The theorem is Sturm's law of large numbers for barycentres in global NPC spaces (Abstract; Theorem 2.4).

## Depends on

- [Bhv Distance](../../inference-and-comparison/tree-space-and-likelihood-supertrees/tree-space/bhv-distance.md)

## Proof depends on

- [The space of phylogenetic trees is CAT(0)](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)

The proof also uses Sturm's law of large numbers for barycentres in global NPC spaces, which has no page yet.

## Expansion

The proof uses Sturm's law of large numbers for barycentres in global NPC spaces; a page for it, linked here, is needed before this page is ready.

## Sources

- Ezra Miller, Megan Owen, J. Scott Provan, "Polyhedral computational geometry for averaging metric phylogenetic trees", arXiv:1211.7046 (revised version); Advances in Applied Mathematics (2015). Section 1.1 (tree space $\mathcal T_n$), Section 2 (the mean and variance $S$), Definition 2.3, Theorem 2.4 and the text before it. <https://doi.org/10.48550/arXiv.1211.7046>. Published version: Advances in Applied Mathematics 68 (2015), 51–91, <https://doi.org/10.1016/j.aam.2015.04.002>; the locator above refers to the arXiv version.
