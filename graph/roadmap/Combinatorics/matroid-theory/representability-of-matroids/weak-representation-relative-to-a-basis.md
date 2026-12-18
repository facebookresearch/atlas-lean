# Weak representations relative to a matroid basis

Fix a finite matroid $M=(E,r)$, a basis $B$ of $M$, a field $F$ and an integer $c\ge 1$. Let $A=(A_e)_{e\in E}$ be subspaces of a common $F$-vector space with $\dim_F A_e=c$ for every $e$. Write $r_A^c(X)=\dim_F(\sum_{e\in X}A_e)/c$ for the normalized rank of $X\subseteq E$.

The arrangement $A$ is a *weak $c$-representation of $M$ with respect to $B$* if it satisfies both conditions:

1. $r_A^c(X)\le r(X)$ for every $X\subseteq E$.
2. $r_A^c(Y)=r(Y)$ for every $Y\subseteq E$ with $|Y\setminus B|\le 1$.

In contrast, a representation as a $c$-arrangement requires equality on **every** subset. The weak condition does not require every subspace sum to have dimension divisible by $c$.

## Depends on

- [Matroids](matroids-given-by-rank-functions.md)
- [Field](../../../Algebra/rings-and-fields/field.md)

## Proof depends on

None.

## Sources

- L. Kühne and G. Yashfe, “Representability of matroids by $c$-arrangements is undecidable”, *Israel Journal of Mathematics* 252 (2022), 95–147, [doi:10.1007/s11856-022-2345-z](https://doi.org/10.1007/s11856-022-2345-z). In [arXiv:1912.06123v2](https://arxiv.org/abs/1912.06123v2): Definitions 3.1(a)–(c), 3.3(b) and 3.5(a)–(b); §2, the paragraph before the introduction of inflation. (not read; unverified)
