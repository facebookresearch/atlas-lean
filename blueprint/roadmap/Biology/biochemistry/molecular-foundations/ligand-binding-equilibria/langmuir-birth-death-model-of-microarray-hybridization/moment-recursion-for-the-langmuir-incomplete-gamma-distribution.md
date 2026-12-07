# Moment recursion for the Langmuir–incomplete gamma distribution

The integer moments of a Langmuir–incomplete gamma random variable satisfy a first-order affine recurrence determined by the shape parameter $\alpha$, rate parameter $\beta$, and boundary atom weight $\pi_{\alpha, \beta}$; in particular, its mean equals $\alpha / \beta$.

**Setting.** Let $\alpha, \beta \in \mathbb{R}$ satisfy $\beta > \alpha > 0$, and let $Z$ be a random variable distributed according to the [Langmuir–incomplete gamma distribution](langmuir-incomplete-gamma-distribution.md) $LIG(\alpha, \beta)$, with boundary atom weight $\pi_{\alpha, \beta}$.

**Lemma.** For every integer $m \ge 0$,

$$
\mathbb{E} Z^{m+1} = \frac{m + \alpha}{\beta}\,\mathbb{E} Z^m - \frac{m}{\beta}\,\pi_{\alpha, \beta}.
$$

In particular, setting $m = 0$ gives $\mathbb{E} Z = \alpha / \beta$.

## Depends on

- [Langmuir–incomplete gamma distribution](langmuir-incomplete-gamma-distribution.md)

## Proof depends on

- [Langmuir–incomplete gamma distribution](langmuir-incomplete-gamma-distribution.md)

## Expansion

For $W \sim IG(\alpha, \beta, 1)$, integration by parts on $\int_0^1 x^{m+\alpha} e^{-\beta x}\,dx$ (using $m + \alpha > 0$ so the boundary term at $x = 0$ vanishes) gives

$$
\mathbb{E} W^{m+1} = \frac{m + \alpha}{\beta}\,\mathbb{E} W^m - \frac{\beta^{\alpha - 1} e^{-\beta}}{\Gamma(\alpha, \beta)}.
$$

Substituting the mixture moment identity

$$
\mathbb{E} Z^k = (1 - \pi_{\alpha, \beta})\,\mathbb{E} W^k + \pi_{\alpha, \beta}
$$

yields the residual term

$$
\frac{\beta - \alpha}{\beta}\pi_{\alpha, \beta} - (1 - \pi_{\alpha, \beta})\frac{\beta^{\alpha - 1} e^{-\beta}}{\Gamma(\alpha, \beta)},
$$

which vanishes identically by the definition of $\pi_{\alpha, \beta}$.

## Sources

- Grzegorz A. Rempala and Iwona Pawlikowska, "Limit theorems for hybridization reactions on oligonucleotide microarrays", *Journal of Multivariate Analysis* 99(9) (2008), 2082–2095, <https://doi.org/10.1016/j.jmva.2008.02.014>; section and lemma locators verified in the authors' manuscript arXiv:0802.1192v1 (2008), Section 3 (Lemma 1), <https://doi.org/10.48550/arXiv.0802.1192>.
