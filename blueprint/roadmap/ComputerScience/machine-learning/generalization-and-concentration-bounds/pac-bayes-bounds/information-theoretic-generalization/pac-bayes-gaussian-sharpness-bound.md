# Gaussian PAC-Bayes sharpness generalization bound

Specializing the PAC-Bayes bound to an isotropic Gaussian prior $\mathcal{N}(w_0, \sigma^2 I_d)$ and posterior $\mathcal{N}(w, \sigma^2 I_d)$ bounds expected perturbed population risk by empirical sharpness plus $\sqrt{(\|w - w_0\|_2^2/(2\sigma^2) + \log(2\sqrt{n}/\delta))/(2n)}$.

Let $d \ge 1$, $n \ge 8$, $\sigma > 0$, and $\delta \in (0, 1)$. Fix a data-independent reference parameter vector $w_0 \in \mathbb{R}^d$ (for example, random network initialization), and let $\ell : \mathbb{R}^d \times \mathcal{Z} \to [0, 1]$ be a measurable bounded loss function.

Take the isotropic Gaussian prior $P = \mathcal{N}(w_0, \sigma^2 I_d)$ and, for any parameter vector $w \in \mathbb{R}^d$, the shifted posterior $Q_w = \mathcal{N}(w, \sigma^2 I_d)$. Their Kullback–Leibler divergence has the closed form

$$
D_{\mathrm{KL}}(Q_w \,\|\, P) = \frac{\|w - w_0\|_2^2}{2 \sigma^2}.
$$

Combining this Gaussian KL identity with the sharpened McAllester / Maurer PAC-Bayes bound ($n \ge 8$) yields: with probability at least $1 - \delta$ over an i.i.d. sample $S \sim \mu^{\otimes n}$, simultaneously for every $w \in \mathbb{R}^d$,

$$
\mathbb{E}_{u \sim \mathcal{N}(0, \sigma^2 I_d)}\bigl[L_\mu(w + u)\bigr] \le \mathbb{E}_{u \sim \mathcal{N}(0, \sigma^2 I_d)}\bigl[L_S(w + u)\bigr] + \sqrt{\frac{\dfrac{\|w - w_0\|_2^2}{2 \sigma^2} + \log\!\left(\dfrac{2 \sqrt{n}}{\delta}\right)}{2 n}}.
$$

Decomposing $\mathbb{E}_u[L_S(w + u)] - L_S(w)$ as empirical sharpness exhibits the direct trade-off between flatness under $\sigma$-scale weight noise and distance from initialization $\|w - w_0\|_2 / \sigma$. Choosing $\sigma$ from a data-independent countable grid incurs only a union-bound penalty inside the logarithm (as in Dziugaite and Roy, 2017, who apply the PAC-Bayes-kl bound with the same Gaussian KL term).

## Depends on

- [Expected risk](../../rademacher-and-margin-bounds/risk.md)
- [Empirical risk](../../rademacher-and-margin-bounds/empirical-risk.md)
- [McAllester's PAC-Bayes bound with log of root m and its Occam corollary](../pac-bayes-kl-and-catoni-bounds/mcallester-bound-sharpened-and-occam.md)

## Proof depends on

- [Expected risk](../../rademacher-and-margin-bounds/risk.md)
- [Empirical risk](../../rademacher-and-margin-bounds/empirical-risk.md)
- [Catoni's PAC-Bayes bound](../catoni-pac-bayes.md)
- [Seeger's PAC-Bayes-kl bound for binary losses](../pac-bayes-kl-and-catoni-bounds/pac-bayes-kl-bound.md)
- [McAllester's PAC-Bayes bound with log of root m and its Occam corollary](../pac-bayes-kl-and-catoni-bounds/mcallester-bound-sharpened-and-occam.md)

## Sources

- G. K. Dziugaite and D. M. Roy, *Computing nonvacuous generalization bounds for deep (stochastic) neural networks with many more parameters than training data*, Proceedings of the 33rd Conference on Uncertainty in Artificial Intelligence (UAI 2017), Section 2 (Gaussian prior/posterior PAC-Bayes specialization). <https://auai.org/uai2017/proceedings/papers/173.pdf>
- P. Alquier, *User-friendly introduction to PAC-Bayes bounds*, Foundations and Trends in Machine Learning 17(2) (2024), 174–303, Section 3.2.2 (Maurer–McAllester $\log(2\sqrt{n}/\delta)/(2n)$ form for $n \ge 8$). <https://doi.org/10.1561/2200000100>
