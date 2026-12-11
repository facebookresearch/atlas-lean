# Banach-lattice characterization of phase retrieval via disjoint supports

In a real Banach lattice $X$ (such as $L^p(\Omega, \mu)$ or $C(K)$), a linear subspace $E \subseteq X$ does real phase retrieval if and only if $E$ contains no nonzero disjoint pair, and does stable phase retrieval if and only if $E$ contains no almost-disjoint pair, unifying the finite-dimensional complement property with infinite-dimensional disconnected-support instability.

Let $X$ be a real Banach lattice (with lattice modulus $|x| = x \vee (-x)$ and infimum $x \wedge y$) and let $E \subseteq X$ be a linear subspace.

1. **Injectivity via disjointness.** $E$ does **phase retrieval** (meaning $|f| = |g|$ for $f, g \in E$ implies $f = \pm g$) if and only if $E$ contains no pair of nonzero disjoint elements $u, v \in E \setminus \{0\}$ satisfying $|u| \wedge |v| = 0$.
2. **Stability via almost-disjoint pairs.** For $\varepsilon > 0$, $E$ contains *$\varepsilon$-almost disjoint pairs* if there are $f, g \in E$ with $\|f\|_X = \|g\|_X = 1$ and $\bigl\| |f| \wedge |g| \bigr\|_X < \varepsilon$. Let $C \ge 1$ and $\varepsilon > 0$. If $E$ does $C$-stable phase retrieval ($\min(\|f - g\|_X, \|f + g\|_X) \le C \||f| - |g|\|_X$ for all $f, g \in E$), then it contains no $\frac{1}{C}$-almost disjoint pairs; if $E$ contains no $\varepsilon$-almost disjoint pairs, then it does $\frac{2}{\varepsilon}$-stable phase retrieval. In particular, $E$ does stable phase retrieval if and only if it does not contain almost disjoint pairs, that is, $\varepsilon$-almost disjoint pairs for every $\varepsilon > 0$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Real complement property and the $2n - 1$ injectivity threshold](real-complement-property-characterization.md)

## Proof depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Real complement property and the $2n - 1$ injectivity threshold](real-complement-property-characterization.md)

## Sources

- D. Freeman, T. Oikhberg, B. Pineau, and M. A. Taylor, *Stable phase retrieval in function spaces*, Math. Ann. 390 (2024), 1–43, §1–§2, Proposition 2.2, [doi:10.1007/s00208-023-02758-9](https://doi.org/10.1007/s00208-023-02758-9).
- R. Alaifari and P. Grohs, *Phase retrieval in the general setting of continuous frames for Banach spaces*, SIAM J. Math. Anal. 49 (2017), 1895–1911, [doi:10.1137/16M1071481](https://doi.org/10.1137/16M1071481).
