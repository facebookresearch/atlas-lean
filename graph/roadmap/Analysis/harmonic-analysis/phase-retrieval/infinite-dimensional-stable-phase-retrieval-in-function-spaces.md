# Infinite-dimensional stable phase retrieval in function spaces

Although no countable or localized continuous frame on an infinite-dimensional Hilbert space admits stable phase retrieval, there do exist infinite-dimensional closed subspaces of $L^p([0, 1])$ ($1 \le p \le \infty$) that perform $C$-stable phase retrieval, proving that phase-retrieval instability is driven by localization rather than infinite dimensionality alone.

Let $1 \le p \le \infty$ and consider the real function space $L^p([0, 1]) = L^p([0, 1], \mathbb{R})$.

1. **Existence of infinite-dimensional stably phase-retrieving subspaces (Freeman–Oikhberg–Pineau–Taylor).** For every $1 \le p \le \infty$, there exists an infinite-dimensional closed subspace $E \subset L^p([0, 1])$ and a constant $C \ge 1$ such that for all $f, g \in E$,

$$
\inf_{|\alpha| = 1} \|f - \alpha g\|_{L^p([0, 1])} \le C\,\bigl\| |f| - |g| \bigr\|_{L^p([0, 1])}.
$$

2. **Obstruction for $\ell^p$ and localized frames.** By contrast, no infinite-dimensional subspace of $c_0$ or $\ell^p(\mathbb{N})$ ($1 \le p < \infty$) can perform stable phase retrieval (since every infinite-dimensional subspace of $\ell^p(\mathbb{N})$ contains normalized block bases with arbitrarily small overlap), matching the universal instability of countable Hilbert-space frames.

## Depends on


- [Banach-lattice characterization of phase retrieval via disjoint supports](banach-lattice-phase-retrieval-and-disjoint-support.md)
- [Universal instability of infinite-dimensional frame phase retrieval](infinite-dimensional-phase-retrieval-instability.md)
- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)

## Proof depends on


- [Banach-lattice characterization of phase retrieval via disjoint supports](banach-lattice-phase-retrieval-and-disjoint-support.md)
- [Universal instability of infinite-dimensional frame phase retrieval](infinite-dimensional-phase-retrieval-instability.md)
- [Gaussian spans give stable phase retrieval in real finite-exponent Lebesgue spaces](gaussian-spans-for-stable-phase-retrieval.md)

## Expansion

- The Gaussian construction establishes existence for $1\le p<\infty$. The endpoint $p=\infty$ requires a separate construction of an infinite-dimensional closed subspace with a uniform stability bound in the essential-supremum norm.
- For $c_0$ and $\ell^p(\mathbb N)$ with $1\le p<\infty$, establish the gliding-hump step: find normalized vectors in any infinite-dimensional subspace that are arbitrarily well approximated by disjointly supported finite blocks. The vectors in the subspace need not themselves be finitely supported. Use the resulting arbitrarily small overlap to rule out a uniform stability constant.
- The existing frame-instability dependency covers countable Hilbert-space frames. The continuous-frame clause still requires a precise localization hypothesis and an instability argument under that hypothesis.

## Sources

- D. Freeman, T. Oikhberg, B. Pineau, and M. A. Taylor, *Stable phase retrieval in function spaces*, Math. Ann. 390 (2024), 1–43, Theorems 1.1–1.4 and §3, [doi:10.1007/s00208-023-02758-9](https://doi.org/10.1007/s00208-023-02758-9).
- J. Cahill, P. G. Casazza, and I. Daubechies, *Phase retrieval in infinite-dimensional Hilbert spaces*, Trans. Amer. Math. Soc. Ser. B 3 (2016), 63–76, [doi:10.1090/btran/12](https://doi.org/10.1090/btran/12).
