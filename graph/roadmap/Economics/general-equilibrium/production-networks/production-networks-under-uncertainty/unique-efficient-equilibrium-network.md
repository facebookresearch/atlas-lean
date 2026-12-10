# Unique efficient equilibrium network

In the [technique choice under uncertainty and equilibrium](technique-choice-under-uncertainty-and-equilibrium.md), write $a_i = \log A_i$, $a(\alpha) = (a_1(\alpha_1), \dots, a_n(\alpha_n))$ and $\mathcal L(\alpha) = (I - \alpha)^{-1}$, and let

$$\bar a(\omega) = \max\{\omega^{\top}a(\alpha) : \alpha \in \mathcal A,\ \beta^{\top}(I - \alpha)^{-1} = \omega^{\top}\},$$

and let

$$\mathcal O = \{\omega \in \mathbb{R}^n_{\ge0} : \omega \ge \beta,\ \omega^{\top}(\mathbf 1 - \bar\alpha) \le 1\},$$

where $\bar\alpha = (\bar\alpha_i)_i$.

**Theorem.**

1. *(Technique choice.)* In equilibrium each firm solves

    $$\alpha^*_i \in \arg\max_{\alpha_i \in \mathcal A_i}\ a_i(\alpha_i) - \sum_j\alpha_{ij}R_j(\alpha^*),$$

    with risk-adjusted log prices

    $$R(\alpha^*) = -\mathcal L(\alpha^*)\bigl(\mu + a(\alpha^*)\bigr) + (\rho - 1)\,\mathcal L(\alpha^*)\Sigma\,\mathcal L(\alpha^*)^{\top}\beta.$$

2. *(Domar weights.)* The efficient Domar weights solve

    $$\max_{\omega \in \mathcal O}\ \omega^{\top}\mu + \bar a(\omega) - \frac12(\rho - 1)\omega^{\top}\Sigma\omega.$$

    This objective is strictly concave, with a unique maximizer $\omega^*$ and a unique network $\alpha(\omega^*)$ attaining it.

3. There is a unique equilibrium, and it is efficient.

## Depends on

- [Technique choice under uncertainty and equilibrium](technique-choice-under-uncertainty-and-equilibrium.md)

## Proof depends on

- [Moments of log GDP under a fixed network](moments-of-log-gdp-under-a-fixed-network.md)
- [Efficient networks maximize mean-variance welfare](efficient-networks-maximize-mean-variance-welfare.md)

## Proof sketch

A proof must:

- for part 1, write $\lambda = \log\Lambda = -(1-\rho)\sum_i\beta_ip_i$ and $\log K_i = -(\varepsilon_i + a_i(\alpha_i)) + \sum_j\alpha_{ij}p_j$. Then compute the expectation of the discounted cost with the lognormal formula, so the firm's problem reduces to the linear-minus-concave form;
- for part 2, rewrite the planner's problem through the affine constraint $\alpha^{\top}\omega = \omega - \beta$. Show that $\bar a$ is strictly concave by strict concavity of each $a_i$, and that the feasible set is convex;
- for part 3, show that every equilibrium network satisfies the first-order conditions of the strictly concave planner's problem, so it coincides with the unique efficient network.

## Sources

- A. Kopytov, B. Mishra, K. Nimark and M. Taschereau-Dumouchel, "Endogenous production networks under supply chain uncertainty", *Econometrica* 92(5):1621–1659, 2024, <https://doi.org/10.3982/ECTA20629>: Lemma 2, Corollary 2, Lemma 4 and Proposition 1, with proofs in Appendix A of the Supplementary Material, pages 2–8.
