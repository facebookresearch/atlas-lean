# The space of Hodge classes of bounded norm is analytic and finite over the base

Let $S$ be a connected complex manifold and $(\mathbb V_{\mathbb Z},\mathcal F^\bullet,Q)$ a [polarized variation of integral Hodge structure](../variations-of-hodge-structure/variation-of-hodge-structure.md) of even weight $2p$ on $S$. Let $\Lambda=\mathbb V_{\mathbb Z}/\mathrm{torsion}$, and let $|\Lambda|\to S$ be the covering space whose fibre over $s$ is the lattice $\Lambda_s$; it is a complex manifold with the structure pulled back from $S$. For an integer $K\ge0$ let

$$
S^{(K)}=\bigl\{(s,\lambda)\in|\Lambda|:\ \lambda\in\mathcal F^p\mathcal V_s,\ Q(\lambda,\lambda)\le K\bigr\},
$$

the space of the integral classes of type $(p,p)$ with squared norm $Q(\lambda,\lambda)$ at most $K$, and let $\pi:S^{(K)}\to S$ be the projection.

1. $S^{(K)}$ is a closed analytic subset of $|\Lambda|$. Over a simply connected open set $U\subseteq S$ it is the disjoint union of the sets $\{(s,\lambda_s):s\in S_\lambda\}$, where $\lambda$ runs through the flat sections of $\Lambda$ on $U$ with $Q(\lambda,\lambda)\le K$ and $S_\lambda=\{s\in U:\lambda_s\in\mathcal F^p\mathcal V_s\}$.
2. The map $\pi$ is proper with finite fibres.
3. $Q(\lambda,\lambda)>0$ for all $(s,\lambda)\in S^{(K)}$ with $\lambda\ne0$. The zero section $\{(s,0):s\in S\}$ is open and closed in $S^{(K)}$, and the image under $\pi$ of its complement is the set of the points $s$ with a class $\lambda\in\Lambda_s\cap\mathcal F^p\mathcal V_s$ that satisfies $0<Q(\lambda,\lambda)\le K$.

## Depends on

- [Polarized variation of Hodge structure](../variations-of-hodge-structure/variation-of-hodge-structure.md)
- [Hodge locus of a variation of Hodge structure](hodge-locus-of-a-variation-of-hodge-structure.md), for the sets $S_\lambda$

## Proof depends on

- [Polarized Hodge structures](../kahler-hodge-theory/polarized-hodge-structures.md), for the positive definite Hermitian form and for the opposed filtrations $\mathcal F^r_s$ and $\overline{\mathcal F^{2p-r+1}_s}$, by which the Hodge summands depend continuously on $s$

## Expansion

A good expansion compares the Hodge norms at the points of a compact simply connected set with one fixed norm, so that only finitely many flat sections occur there.

## Sources

- E. Cattani, P. Deligne, and A. Kaplan, *On the locus of Hodge classes*, [J. Amer. Math. Soc. 8 (1995), 483–506](https://doi.org/10.1090/S0894-0347-1995-1273413-2), for the space of pairs $(s,\lambda)$.

The proof is derived here.
