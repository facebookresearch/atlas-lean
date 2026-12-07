# Banach-lattice characterization of phase retrieval via disjoint supports

In a real Banach lattice $X$ (such as $L^p(\Omega, \mu)$ or $C(K)$), a linear subspace $E \subseteq X$ does real phase retrieval if and only if $E$ contains no nonzero disjoint pair, and does stable phase retrieval if and only if $E$ contains no almost-disjoint pair, unifying the finite-dimensional complement property with infinite-dimensional disconnected-support instability.

Let $X$ be a real Banach lattice (with lattice modulus $|x| = x \vee (-x)$ and infimum $x \wedge y$) and let $E \subseteq X$ be a linear subspace.

1. **Injectivity via disjointness.** $E$ does **phase retrieval** (meaning $|f| = |g|$ for $f, g \in E$ implies $f = \pm g$) if and only if $E$ contains no pair of nonzero disjoint elements $u, v \in E \setminus \{0\}$ satisfying $|u| \wedge |v| = 0$.
2. **Quantitative stability via almost-disjointness.** $E$ does **$C$-stable phase retrieval** ($\min(\|f - g\|_X, \|f + g\|_X) \le C \||f| - |g|\|_X$ for all $f, g \in E$, with $C \ge 1$) if and only if there exists $\delta > 0$ (depending explicitly on $C$) such that for all $u, v \in E$,

$$
\bigl\| |u| \wedge |v| \bigr\|_X \ge \delta \min(\|u\|_X, \|v\|_X).
$$

Indeed, for any $u, v \in E$, putting $f = u + v$ and $g = u - v$ satisfies the lattice identity $||u + v| - |u - v|| = 2(|u| \wedge |v|)$, while $f - g = 2v$ and $f + g = 2u$, giving an exact equivalence between stability constants and the almost-disjointness parameter $\delta$. Taking $X = \mathbb{R}^m$ with $E = \operatorname{im}(\Phi)$ recovers the real complement property directly.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Real complement property and the $2n - 1$ injectivity threshold](real-complement-property-characterization.md)

## Proof depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Real complement property and the $2n - 1$ injectivity threshold](real-complement-property-characterization.md)

## Sources

- D. Freeman, T. Oikhberg, B. Pineau, and M. A. Taylor, *Stable phase retrieval in function spaces*, Math. Ann. 390 (2024), 1–43, §1–§2, Proposition 2.2, [doi:10.1007/s00208-023-02758-9](https://doi.org/10.1007/s00208-023-02758-9).
- R. Alaifari and P. Grohs, *Phase retrieval in the general setting of continuous frames for Banach spaces*, SIAM J. Math. Anal. 49 (2017), 1895–1911, [doi:10.1137/16M1071481](https://doi.org/10.1137/16M1071481).
