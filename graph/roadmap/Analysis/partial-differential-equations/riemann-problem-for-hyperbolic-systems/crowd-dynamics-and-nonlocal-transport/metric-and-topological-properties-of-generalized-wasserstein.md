# Metric, completeness, weak-convergence and flat-norm properties of $W_p^{a,b}$

The Piccoli–Rossi generalized Wasserstein distance $W_p^{a,b}$ is a complete metric on the space of all finite nonnegative Borel measures on $\mathbb{R}^d$, its convergent sequences are the tight weakly convergent ones, it is bounded above and below by masses, and $W_1^{1,1}$ equals the flat metric.

Let $d \ge 1$, $p \in [1, \infty)$ and $a, b \in (0, \infty)$, and let $\mathcal{M}$, $|\cdot|$ and $W_p^{a,b}$ be as on the page defining the generalized Wasserstein distance: $\mathcal{M}$ is the space of all finite nonnegative Borel measures on $\mathbb{R}^d$, with no moment condition. A set $S \subset \mathcal{M}$ is **tight** if for every $\varepsilon > 0$ there is a compact $K \subset \mathbb{R}^d$ with $\mu(\mathbb{R}^d \setminus K) < \varepsilon$ for all $\mu \in S$. Then:

1. (**Metric.**) $W_p^{a,b}$ is a distance on $\mathcal{M}$. In its defining infimum one may restrict to $\tilde{\mu} \le \mu$ and $\tilde{\nu} \le \nu$ (that is, $\tilde{\mu}(A) \le \mu(A)$ and $\tilde{\nu}(A) \le \nu(A)$ for every Borel set $A$), and the infimum is attained (Piccoli–Rossi 2014, Proposition 1).
2. (**Mass bounds.**) For all $\mu, \nu \in \mathcal{M}$,

    $$
    a\,\bigl||\mu| - |\nu|\bigr| \le W_p^{a,b}(\mu, \nu) \le a\,(|\mu| + |\nu|)
    $$

    (Piccoli–Rossi 2014, Proposition 2).
3. (**Convergence.**) For $\mu_n, \mu \in \mathcal{M}$, $W_p^{a,b}(\mu_n, \mu) \to 0$ if and only if $\mu_n$ converges weakly to $\mu$ and $\{\mu_n\}$ is tight (Piccoli–Rossi 2014, Theorem 3).
4. (**Completeness.**) The metric space $(\mathcal{M}, W_p^{a,b})$ is complete (Piccoli–Rossi 2014, Proposition 4).
5. (**Flat-norm duality.**) For all $\mu, \nu \in \mathcal{M}$,

    $$
    W_1^{1,1}(\mu, \nu) = \sup\Bigl\{ \int_{\mathbb{R}^d} f \, d(\mu - \nu) \;:\; f \in C_c(\mathbb{R}^d),\ \|f\|_\infty \le 1,\ \|f\|_{\mathrm{Lip}} \le 1 \Bigr\},
    $$

    where $C_c(\mathbb{R}^d)$ is the space of compactly supported continuous real functions and $\|f\|_{\mathrm{Lip}}$ is the Lipschitz constant of $f$; the right-hand side is the flat metric (Piccoli–Rossi 2016, Section 3, Theorem 13).

## Depends on

- [Piccoli–Rossi generalized Wasserstein distance for measures with unequal mass](generalized-wasserstein-distance-piccoli-rossi.md)

## Proof depends on

- [Piccoli–Rossi generalized Wasserstein distance for measures with unequal mass](generalized-wasserstein-distance-piccoli-rossi.md)
- [Triangle inequality for the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-triangle.md)
- [Kantorovich–Rubinstein formula](../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)

## Sources

- [B. Piccoli and F. Rossi, Generalized Wasserstein distance and its application to transport equations with source, *Arch. Ration. Mech. Anal.* 211 (2014), 335–358](https://doi.org/10.1007/s00205-013-0669-x), Sections 1.2–1.3, Propositions 1, 2 and 4 and Theorem 3 (Propositions 5, 11 and 15 and Theorem 13 in arXiv:1206.3219v1).
- [B. Piccoli and F. Rossi, On properties of the generalized Wasserstein distance, *Arch. Ration. Mech. Anal.* 222 (2016), 1339–1365](https://doi.org/10.1007/s00205-016-1026-7), Section 3, Definition 12 and Theorem 13 (numbering of arXiv:1304.7014v3).
