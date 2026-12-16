# Analytic interpolation lemma

For a real number $R > 0$ and a function $f$ on the closed disc $D(0, R) = \{ z \in \mathbb{C} :
\lvert z \rvert \le R \}$, let $\lvert f \rvert_R = \sup_{z \in D(0, R)} \lvert f(z) \rvert$. Let $S$
and $T$ be positive integers, $\varepsilon$ a real number with $0 < \varepsilon < 1/2$, and $f
\colon \mathbb{C} \to \mathbb{C}$ an entire function. Then

$$\lvert f \rvert_1 \le 4 \Bigl(\frac{(S - 1)!^2 \operatorname{sh} \pi}{\pi (2S - 1)!}\Bigr)^T
\lvert f \rvert_S + \frac{ST}{\varepsilon} \Bigl(\frac{\operatorname{sh} \pi}{\cos \pi
\varepsilon}\Bigr)^T \max_{\substack{j \in \mathbb{Z},\ \lvert j \rvert < S \\ \ell \in
\mathbb{N},\ \ell < T}} \Bigl\lvert \frac{1}{2^\ell \ell!} f^{(\ell)}(j) \Bigr\rvert,$$

and in particular

$$\lvert f \rvert_1 \le 4 \Bigl(\frac{10}{4^S}\Bigr)^T \lvert f \rvert_S + 12\, S T\, (12)^T
\max_{\substack{j \in \mathbb{Z},\ \lvert j \rvert < S \\ \ell \in \mathbb{N},\ \ell < T}} \Bigl\lvert
\frac{1}{2^\ell \ell!} f^{(\ell)}(j) \Bigr\rvert.$$

This is Proposition 5.1 of Gaudron and Rémond, an approximate Schwarz lemma in the manner of
Cijsouw and Waldschmidt, used to extrapolate on derivatives in the proof of the [key
theorem](key-theorem.md).

Their proof (pp. 15–16): for $S = 1$ the statement is a tautology, so let $S \ge 2$, $P =
\prod_{j = 1 - S}^{S - 1} (X - j)$ and $Q = P^T$. Apply [Hermite's interpolation
formula](../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/hermite-interpolation-formula-circles.md) at the points $z$ with $\min(\lvert z \rvert, 2 \lvert 1 -
z \rvert, 2 \lvert 1 + z \rvert) = 1$, which lie at distance at least $\varepsilon$ from the small
circles $\Gamma_j$. On $\Gamma = \{ \lvert \zeta \rvert = S \}$, $\lvert \zeta - z \rvert \ge S -
3/2 \ge S/4$ and $\lvert Q(\zeta) \rvert \ge (2S - 1)!^T$, so the integral over $\Gamma$ is at most
$4 \lvert f \rvert_S / (2S - 1)!^T$; on $\Gamma_j$, $\lvert \zeta - j \rvert \le 1/2$, $\lvert \zeta -
z \rvert \ge \varepsilon$ and $\lvert Q(\zeta) \rvert \ge (S - 1)!^{2T} \pi^{-T} (\cos \pi
\varepsilon)^T$, each $\Gamma_j$ having length at most $\pi$. These bounds come from the [bounds for
the interpolation polynomial](interpolation-polynomial.md), items (1), (2) and (4), which also give
$\lvert Q(z) \rvert \le (S - 1)!^{2T} \pi^{-T} (\operatorname{sh} \pi)^T$ (item (3)); the maximum
principle bounds $\lvert f \rvert_1$ by the supremum on the curve. The second form follows with
$\varepsilon = 1/12$ and the [numerical estimates](../../../../Analysis/inequalities/numerical-bounds-of-the-gaudron-r-mond-period-th/interpolation-numerics.md) $\frac{(S - 1)!^2
\operatorname{sh} \pi}{\pi (2S - 1)!} \le \frac{8 \operatorname{sh} \pi}{3 \pi} 4^{-S}$, $\frac{8
\operatorname{sh} \pi}{3 \pi} \le 10$ and $\frac{\operatorname{sh} \pi}{\cos(\pi/12)} \le 12$.

## Proof depends on

- [Bounds for the interpolation polynomial](interpolation-polynomial.md) (Lemme 5.2)
- [Hermite's interpolation formula on circles](../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/hermite-interpolation-formula-circles.md)
- [Numerical estimates for the interpolation lemma](../../../../Analysis/inequalities/numerical-bounds-of-the-gaudron-r-mond-period-th/interpolation-numerics.md)

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>: §5,
  Proposition 5.1, p. 14; the comparison with Cijsouw and Waldschmidt, p. 15; the proof, pp. 15–16.
