# The elements whose multiple stays in a subspace that grows by one

Let $L/F$ be a field extension, let $a\in L$ be transcendental over $F$, and let $U\subseteq L$ be an $F$-linear subspace of finite dimension $m\ge 2$ with $\dim_F(U+aU)=m+1$. Put $Z=\{u\in U:au\in U\}$. Then $Z$ is a subspace of $U$ with

$$
\dim_F Z=m-1,\qquad Z+aZ=U,\qquad \dim_F(Z+aZ)=\dim_F Z+1 .
$$

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Algebraic element](../../extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md), for transcendental elements
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [Adding a transcendental multiple enlarges every nonzero finite-dimensional subspace](a-transcendental-multiple-enlarges-every-finite-dimensional-subspace.md)
- The dimension formula $\dim(V+W)+\dim(V\cap W)=\dim V+\dim W$ for subspaces (Mathlib's `Submodule.finrank_sup_add_finrank_inf_eq`)

## Expansion

The proof applies the dimension formula to $U$ and $aU$ and the growth lemma to $Z$. A source check compares the statement with the cited article.

## Sources

- Christine Bachoc, Oriol Serra and Gilles Zémor, *An analogue of Vosper’s theorem for extension fields*, *Math. Proc. Cambridge Philos. Soc.* **163** (2017), no. 3, 423–452, DOI `10.1017/S0305004117000044`, arXiv:1501.00602v2, §2 (not read; unverified), as background on progression bases.

The statement and its proof are derived here.
