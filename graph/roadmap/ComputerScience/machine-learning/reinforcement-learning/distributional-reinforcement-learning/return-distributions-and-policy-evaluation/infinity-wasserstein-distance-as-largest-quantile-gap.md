# The ∞-Wasserstein distance is the largest gap between the quantile functions

Let $\mu$ and $\nu$ be [probability distributions](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb{R}$, with [inverse cumulative distribution functions](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) $F_\mu^{-1}$ and $F_\nu^{-1}$, and let $d_\infty$ be the $\infty$-Wasserstein distance of the [maximal $\infty$-Wasserstein distance](maximal-infinity-wasserstein-distance.md) page. Then

$$d_\infty(\mu, \nu) = \sup_{\tau \in (0, 1)} \bigl\lvert F_\mu^{-1}(\tau) - F_\nu^{-1}(\tau) \bigr\rvert,$$

an equality in $[0, \infty]$.

## Remarks

*The source.* In Bellemare, Dabney and Rowland, Definition 4.12 (p. 87) gives the generalized inverse as $F_\nu^{-1}(\tau) = \inf_{z \in \mathbb{R}} \{z : F_\nu(z) \ge \tau\}$, and Definition 4.13 (p. 87) defines the $\infty$-Wasserstein distance $w_\infty : \mathscr{P}(\mathbb{R}) \times \mathscr{P}(\mathbb{R}) \to [0, \infty]$ by $w_\infty(\nu, \nu') = \sup_{\tau \in (0, 1)} \bigl|F_\nu^{-1}(\tau) - F_{\nu'}^{-1}(\tau)\bigr|$. Their Definition 4.17 (p. 89) calls a joint law $\upsilon \in \mathscr{P}(\mathbb{R}^2)$ a coupling of $\nu$ and $\nu'$ when, for $(Z, Z')$ drawn from $\upsilon$, the first coordinate $Z$ has law $\nu$ and the second $Z'$ has law $\nu'$, and writes $\Gamma(\nu, \nu') \subseteq \mathscr{P}(\mathbb{R}^2)$ for all such couplings. For two laws $\nu, \nu' \in \mathscr{P}(\mathbb{R})$, their Proposition 4.18 (p. 90) then expresses the same distance as $w_\infty(\nu, \nu') = \min_{\upsilon \in \Gamma(\nu, \nu')} \inf\bigl\{z \in \mathbb{R} : \mathbb{P}_{(Z, Z') \sim \upsilon}(|Z - Z'| > z) = 0\bigr\}$, for whose proof they refer the reader to Villani (2008). Bobkov and Ledoux give this representation as their formula (2.3), $W_\infty(\mu, \nu) = \sup_{0 < t < 1} \bigl|F^{-1}(t) - G^{-1}(t)\bigr|$ (p. 14), where $W_\infty$ is the distance that, by the proof of their Theorem 2.8 (p. 11), equals $\inf_\pi \|d\|_{L^\infty(\pi)}$.

The source's claims beyond the statement above. To prove their Lemma 5.25 (p. 143), Bellemare, Dabney and Rowland reduce it to showing that $\Pi_q : \mathscr{P}_\infty(\mathbb{R}) \to \mathscr{P}_\infty(\mathbb{R})$ does not expand $w_\infty$, and obtain this from $w_\infty(\Pi_q \nu_1, \Pi_q \nu_2) = \max_{i = 1, \dots, m} \bigl|F_{\nu_1}^{-1}(\tau_i) - F_{\nu_2}^{-1}(\tau_i)\bigr| \le \sup_{\tau \in (0, 1)} \bigl|F_{\nu_1}^{-1}(\tau) - F_{\nu_2}^{-1}(\tau)\bigr| = w_\infty(\nu_1, \nu_2)$, with $\Pi_q \nu_1 = \frac1m \sum_{i=1}^m \delta_{F_{\nu_1}^{-1}(\tau_i)}$ and $\tau_i = \frac{2i - 1}{2m}$ (p. 143).

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Maximal ∞-Wasserstein distance](maximal-infinity-wasserstein-distance.md)

## Proof depends on

- [Inverse transform sampling](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/inverse-transform-sampling/map-cdf-quantile-restrict-icc.md)
- [The quantile function as a generalized inverse of the cdf](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)
- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Maximal ∞-Wasserstein distance](maximal-infinity-wasserstein-distance.md)

## Sources

- M. G. Bellemare, W. Dabney and M. Rowland, *Distributional Reinforcement Learning*, The MIT Press, 2023, author copy read from the authors' web version, <https://www.distributional-rl.org>, which the authors label a draft and whose section page numbers agree with the table of contents of the published book: Section 4.4, Definitions 4.12, 4.13 and 4.17 and Proposition 4.18 (pp. 87–90); Section 5.9, the proof of Lemma 5.25 (p. 143).
- S. Bobkov and M. Ledoux, *One-Dimensional Empirical Measures, Order Statistics, and Kantorovich Transport Distances*, Memoirs of the American Mathematical Society 261 (2019), no. 1259: the proof of Theorem 2.8 (p. 11) and the representation (2.3) (p. 14).
