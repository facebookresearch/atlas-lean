# Strict growth of a subspace under a transcendental multiplier

Let $L/F$ be a field extension and let $a\in L$ be transcendental over $F$. Let $U\subseteq L$ be a nonzero finite-dimensional $F$-linear subspace, and write $aU=\{au:u\in U\}$ and $U+aU=\{u+av:u,v\in U\}$. Then $aU\not\subseteq U$, and so

$$
\dim_F(U+aU)\ge\dim_FU+1.
$$

For $U=0$ both sides of the inclusion are $0$; the hypothesis $U\ne0$ is needed.

## Depends on

- [Algebraic element](../../extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md), for transcendence over $F$
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Submodule](../../../Algebra/modules/submodule.md)

## Proof depends on

- [A linearly independent family is no larger than a finite spanning set](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)
- A proper subspace of a finite-dimensional space has smaller dimension (`Submodule.finrank_lt_finrank_of_lt` in Mathlib), applied to $U\subsetneq U+aU$

## Expansion

First compare the statement with Lemmas 4 and 5 of the cited article, in the numbering of the preprint, which concern progression bases. No further steps need pages.

## Sources

- The statement for a transcendental multiplier and its proof are derived here.
- Christine Bachoc, Oriol Serra and Gilles Zémor, *An analogue of Vosper’s theorem for extension fields*, *Math. Proc. Cambridge Philos. Soc.* **163** (2017), no. 3, 423–452, DOI `10.1017/S0305004117000044`, arXiv:1501.00602v2, §2, Lemmas 4–5, pp. 5–6 (not read; unverified). Background on progression bases only.
