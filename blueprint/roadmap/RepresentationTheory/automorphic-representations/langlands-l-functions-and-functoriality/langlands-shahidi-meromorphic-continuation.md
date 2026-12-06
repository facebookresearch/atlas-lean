# Langlands–Shahidi method for meromorphic continuation of automorphic L-functions

For a Chevalley group $G$ over $\mathbb{Q}$, a maximal parabolic $P = MN$ and an unramified cuspidal representation $\pi$ of $M(\mathbb{A})$, the constant terms of Eisenstein series express the unramified intertwining operator as a ratio of partial $L$-functions $L^S(s, \pi, r_i)$ and give the meromorphic continuation of $L^S(s, \pi, r_1)$.

Let $G$ be a Chevalley group over $K = \mathbb{Q}$, and $P = MN$ a maximal parabolic subgroup with Levi subgroup $M$ and unipotent radical $N$. Let ${}^L M \subset {}^L P \subset {}^L G$ be the corresponding dual parabolic and Levi subgroups, and decompose the adjoint representation $r$ of ${}^L M$ on the Lie algebra ${}^L \mathfrak{n} = \mathrm{Lie}({}^L N)$ into irreducible constituents

$$r = \bigoplus_{i=1}^{m} r_i,$$

ordered by the eigenvalue $i \in \{1, \dots, m\}$ of the fundamental weight attached to $P$. Let $\pi = \bigotimes'_v \pi_v$ be a cuspidal automorphic representation of $M(\mathbb{A})$ that is unramified (has a spherical vector) at every place.

**Theorem (Langlands, *Euler Products*).**

1. **Constant-term ratio (Langlands).** For a finite set $S$ of places containing the archimedean place, the Gindikin–Karpelevich formula expresses the unramified intertwining operator on induced spherical vectors as the ratio

    $$\prod_{i=1}^{m} \frac{L^S(i s, \pi, r_i)}{L^S(1 + i s, \pi, r_i)},$$

    and Langlands's meromorphic continuation of Eisenstein series implies that $L^S(s, \pi, r_1)$ extends meromorphically to $\mathbb{C}$.

## Expansion

The general Langlands–Shahidi method below is stated in Shahidi (1981, 1990, 2010) but is not settled by a source checked at review, so it is kept out of the statement:

1. **Setting.** $K$ a number field, $G$ quasi-split connected reductive over $K$, $P = MN$ a maximal $K$-parabolic subgroup, and $\pi = \bigotimes'_v \pi_v$ a **globally generic** cuspidal automorphic representation of $M(\mathbb{A}_K)$ (i.e. admitting a non-vanishing global Whittaker functional for a non-degenerate character $\psi$ of a maximal unipotent subgroup).
2. **Continuation of every factor.** Each partial $L$-function $L^S(s, \pi, r_i)$, $1 \le i \le m$, extends meromorphically to $\mathbb{C}$ (Langlands proves the case $r_2$ under an additional hypothesis).
3. **Local coefficients and functional equations (Shahidi).** Via the Casselman–Shalika formula for Whittaker coefficients of Eisenstein series and the multiplicativity of Shahidi local coefficients $C_\psi(s, \pi_v)$, there exist local factors $L(s, \pi_v, r_i)$ and $\varepsilon(s, \pi_v, r_i, \psi_v)$ at every place $v$ such that the completed $L$-functions $L(s, \pi, r_i) = \prod_v L(s, \pi_v, r_i)$ satisfy the global functional equations

    $$L(s, \pi, r_i) = \varepsilon(s, \pi, r_i)\,L(1 - s, \pi, r_i^\vee), \qquad 1 \le i \le m,$$

    with non-vanishing on $\mathrm{Re}(s) = 1$ established for $L(s, \pi, r_1)$ in the generic case (in particular for Rankin–Selberg $L$-functions $L(s, \pi_1 \times \pi_2)$ on $\mathrm{GL}_n \times \mathrm{GL}_m$) by Shahidi (1981, §5, Theorem 5.2).

Break into: (1) decomposition of the adjoint action of ${}^L M$ on ${}^L \mathfrak{n}$ into irreducible constituents $r_1, \dots, r_m$ for maximal parabolic subgroups; (2) the Gindikin–Karpelevich formula for unramified intertwining operators; (3) the Casselman–Shalika formula for unramified Whittaker functions; (4) Shahidi's local coefficients $C_\psi(s, \pi_v)$ and their multiplicativity; (5) induction on $m$ to separate the individual factors $L(s, \pi, r_i)$ and prove their meromorphic continuation and functional equations (plus non-vanishing on $\mathrm{Re}(s) = 1$ for generic $r_1$ factors via Shahidi 1981, §5).

## Depends on

- [Automorphic Langlands L-function attached to an L-group representation](automorphic-langlands-l-function.md), for the partial Langlands $L$-functions $L^S(s, \pi, r_i)$
- [Eisenstein series and their meromorphic continuation](../automorphic-forms-on-reductive-groups/eisenstein-series.md), for meromorphic continuation and functional equations of Eisenstein series

## Proof depends on

- [Eisenstein series and their meromorphic continuation](../automorphic-forms-on-reductive-groups/eisenstein-series.md), for constant terms and global functional equations of Eisenstein series
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for unramified intertwining calculations on spherical vectors

## Sources

- R. P. Langlands, *Euler Products*, Yale Mathematical Monographs 1, Yale University Press, 1971, §4–§6 ([IAS](https://publications.ias.edu/rpl/section/21)).
- F. Shahidi, "A proof of Langlands' conjecture on Plancherel measures; complementary series for p-adic groups", Ann. of Math. (2) 132 (1990), 273–330, Theorem 3.5 ([DOI](https://doi.org/10.2307/1971524)).
- F. Shahidi, "On certain L-functions", Amer. J. Math. 103 (1981), 297–355, §5, Theorem 5.2 ([DOI](https://doi.org/10.2307/2374219)).
- F. Shahidi, *Eisenstein Series and Automorphic L-Functions*, AMS Colloquium Publications 58, AMS, 2010, Chapters 4–6 ([DOI](https://doi.org/10.1090/coll/058)).
