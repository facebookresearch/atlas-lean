# Infinite-dimensional stable phase retrieval in function spaces

Although no countable or localized continuous frame on an infinite-dimensional Hilbert space admits stable phase retrieval, there do exist infinite-dimensional closed subspaces of $L^p([0, 1])$ ($1 \le p \le \infty$) that perform $C$-stable phase retrieval, proving that phase-retrieval instability is driven by localization rather than infinite dimensionality alone.

Let $1 \le p \le \infty$ and consider the function space $L^p([0, 1], \mathbb{R})$ (or $L^p([0, 1], \mathbb{C})$).

1. **Existence of infinite-dimensional stably phase-retrieving subspaces (Freeman–Oikhberg–Pineau–Taylor).** For every $1 \le p \le \infty$, there exists an infinite-dimensional closed subspace $E \subset L^p([0, 1])$ and a constant $C \ge 1$ such that for all $f, g \in E$,

$$
\inf_{|\alpha| = 1} \|f - \alpha g\|_{L^p([0, 1])} \le C\,\bigl\| |f| - |g| \bigr\|_{L^p([0, 1])}.
$$

In particular, for $1 \le p < \infty$, any closed subspace $E \subset L^p([0, 1], \mathbb{R})$ of real-valued functions on which the $L^p$ and $L^q$ norms are equivalent for some $q > p$ (such as the closed span of Rademacher functions or a $\Lambda(q)$-set of characters on $\mathbb{T}$) cannot contain almost-disjoint pairs and therefore admits stable phase retrieval (and even complex stable phase retrieval under appropriate $\Lambda(4)$ / Sidon-type constructions).

2. **Obstruction for $\ell^p$ and localized frames.** By contrast, no infinite-dimensional subspace of $c_0$ or $\ell^p(\mathbb{N})$ ($1 \le p < \infty$) can perform stable phase retrieval (since every infinite-dimensional subspace of $\ell^p(\mathbb{N})$ contains normalized block bases with arbitrarily small overlap), matching the universal instability of countable Hilbert-space frames.

## Expansion

Decomposing these contrasting structural theorems into elementary steps requires: (i) the sliding-hump / gliding-hump construction in $\ell^p(\mathbb{N})$ showing every infinite-dimensional subspace contains almost-disjoint unit vectors, proving non-existence in $\ell^p(\mathbb{N})$; (ii) Khintchine's inequality / $\Lambda(q)$-set norm equivalence ($\|f\|_{L^q} \le K \|f\|_{L^p}$ for $q > p$) combined with Hölder's inequality to lower-bound $\||u| \wedge |v|\|_{L^p}$ for real subspaces of $L^p([0, 1])$; and (iii) the complex-scalar extension via almost-disjointness of real/imaginary components and random/lacunary constructions in $L^p([0, 1])$ and $C(K)$.

## Depends on

- [Banach-lattice characterization of phase retrieval via disjoint supports](banach-lattice-phase-retrieval-and-disjoint-support.md)
- [Universal instability of infinite-dimensional frame phase retrieval](infinite-dimensional-phase-retrieval-instability.md)

## Proof depends on

- [Banach-lattice characterization of phase retrieval via disjoint supports](banach-lattice-phase-retrieval-and-disjoint-support.md)
- [Universal instability of infinite-dimensional frame phase retrieval](infinite-dimensional-phase-retrieval-instability.md)

## Sources

- D. Freeman, T. Oikhberg, B. Pineau, and M. A. Taylor, *Stable phase retrieval in function spaces*, Math. Ann. 390 (2024), 1–43, Theorems 1.1–1.4 and §3, [doi:10.1007/s00208-023-02758-9](https://doi.org/10.1007/s00208-023-02758-9).
- J. Cahill, P. G. Casazza, and I. Daubechies, *Phase retrieval in infinite-dimensional Hilbert spaces*, Trans. Amer. Math. Soc. Ser. B 3 (2016), 63–76, [doi:10.1090/btran/12](https://doi.org/10.1090/btran/12).
