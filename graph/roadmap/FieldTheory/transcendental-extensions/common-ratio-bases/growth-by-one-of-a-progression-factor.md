# Growth by one of a factor of a minimal product with a progression

Let $L/F$ be a field extension and $a\in L$ transcendental over $F$. Let $S,T\subseteq L$ be finite-dimensional $F$-linear subspaces of dimensions $s\ge2$ and $t\ge1$, and let $ST$ be the $F$-span of the products $xy$ with $x\in S$ and $y\in T$. Suppose that $(ga^i)_{0\le i<s}$ is an $F$-basis of $S$ for some nonzero $g\in L$. If $\dim_FST=s+t-1$, then

$$
\dim_F(T+aT)=t+1,
$$

where $T+aT=\{u+av:u,v\in T\}$.

## Depends on

- [Algebraic element](../../extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md), for transcendence over $F$
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Span of a set of vectors](../../../LinearAlgebra/bases-and-dimension/span.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md), for bases

## Proof depends on

- [Strict growth of a subspace under a transcendental multiplier](strict-growth-under-a-transcendental-multiplier.md)
- [Product with a cyclic submodule on the right](product-with-a-cyclic-submodule.md), for the product of $T$ with the line spanned by $ga^i$
- An injective linear map preserves the dimension of a finite-dimensional space (`LinearMap.finrank_range_of_inj` in Mathlib), applied to the multiplication by $g$

## Expansion

First compare the statement with Lemmas 4 and 5 of the cited article, in the numbering of the preprint, which concern progression bases. No further steps need pages.

## Sources

- The statement for a transcendental ratio and its proof are derived here.
- Christine Bachoc, Oriol Serra and Gilles Zémor, *An analogue of Vosper’s theorem for extension fields*, *Math. Proc. Cambridge Philos. Soc.* **163** (2017), no. 3, 423–452, DOI `10.1017/S0305004117000044`, arXiv:1501.00602v2, §2, Lemmas 4–5, pp. 5–6 (not read; unverified). Background on progression bases only.
