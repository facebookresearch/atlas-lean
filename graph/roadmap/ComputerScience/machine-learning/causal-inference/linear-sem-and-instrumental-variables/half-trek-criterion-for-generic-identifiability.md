# Half-trek criterion for generic identifiability of linear structural equation models

If every node's parents can be matched by a system of half-treks from suitable nodes with no sided intersection, compatibly with a total order of identification, the linear structural equation model is generically identifiable, and the criterion is decidable in polynomial time.

**Theorem (half-trek criterion).** Let $G=(V,D,B)$ be a mixed graph on $V=\{1,\dots,m\}$ with directed edges $D$ forming an acyclic graph and bidirected edges $B$. Its linear SEM consists of the covariance matrices $\Sigma=(I-\Lambda)^{-\top}\Omega(I-\Lambda)^{-1}$ with $\Lambda$ supported on $D$ and $\Omega$ positive definite supported on the diagonal and $B$. A trek from $i$ to $j$ is a path $i\leftarrow\cdots\leftarrow t\to\cdots\to j$ or $i\leftarrow\cdots\leftarrow t_1\leftrightarrow t_2\to\cdots\to j$, its left side being the part ending at $i$ and its right side the part ending at $j$. A half-trek from $i$ to $j$ is a trek whose left side is trivial ($i=t$ or $i=t_1$). A system of half-treks from a set $Y$ to a set $Z$ with $|Y|=|Z|$ has no sided intersection if its left sides are pairwise vertex-disjoint and its right sides are pairwise vertex-disjoint. Let $\operatorname{htr}(v)$ be the set of vertices reachable from $v$ by a half-trek. A family $(Y_v)_{v\in V}$ satisfies the half-trek criterion if for each $v$: $|Y_v|=|\operatorname{pa}(v)|$; $Y_v\cap(\{v\}\cup\operatorname{sib}(v))=\varnothing$; there is a system of half-treks from $Y_v$ to $\operatorname{pa}(v)$ with no sided intersection; and if one common total order $\prec$ on $V$ satisfies $w\prec v$ for all $v\in V$ and all $w\in Y_v\cap\operatorname{htr}(v)$. If such a family exists, the parametrization $(\Lambda,\Omega)\mapsto\Sigma$ is generically injective: injective outside a proper algebraic subset of the parameter space. Existence of such a family can be decided in time polynomial in $m$ by a sequence of maximum-flow computations.

## Expansion

For each $v$, the half-trek system makes the matrix with rows $[(I-\Lambda)^\top\Sigma]_{w,\operatorname{pa}(v)}$ for $w\in Y_v\cap\operatorname{htr}(v)$ and $\Sigma_{w,\operatorname{pa}(v)}$ for the other $w\in Y_v$ generically invertible by a Lindström–Gessel–Viennot argument, so the coefficients $\Lambda_{\operatorname{pa}(v),v}$ solve a linear system in which only the first kind of row needs coefficients of $w$, and these are known because $w\prec v$; induction along $\prec$ identifies $\Lambda$, and then $\Omega=(I-\Lambda)^\top\Sigma(I-\Lambda)$. A good expansion adds pages for treks and half-treks, sided intersection, the generic invertibility lemma, and the max-flow formulation.

## Depends on

- [Recursive linear structural equations have a unique solution](../finite-node-linear-structural-equation-models-an/eq-solve-iff.md)
- [Acyclic directed mixed graph](../latent-projection-and-c-components/admg.md)

## Proof depends on

- [Recursive linear structural equations have a unique solution](../finite-node-linear-structural-equation-models-an/eq-solve-iff.md)
- [Sullivant-Talaska-Draisma: trek separation characterizes vanishing minors of the covariance matrix](trek-separation-characterizes-vanishing-minors.md)

## Sources

- R. Foygel, J. Draisma, M. Drton, *Half-trek criterion for generic identifiability of linear structural equation models*, The Annals of Statistics 40(3):1682-1713, 2012. Theorem 1. <https://doi.org/10.1214/12-AOS1012>
