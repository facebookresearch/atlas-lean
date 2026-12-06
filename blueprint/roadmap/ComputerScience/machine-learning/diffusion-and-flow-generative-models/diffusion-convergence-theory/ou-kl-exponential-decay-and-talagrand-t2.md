# Exponential TV and $W_2$ mixing of the OU process from KL decay

Combining exponential KL convergence of the Ornstein–Uhlenbeck semigroup with Pinsker's inequality and Gaussian Talagrand $T_2$ yields exponential $O(e^{-t})$ mixing of $q_t$ to $\gamma^d$ in both total variation and $W_2$.

Let $d \ge 1$, let $\gamma^d = \mathcal{N}(0, I_d)$ be the standard Gaussian measure on $\mathbb{R}^d$, let $q$ be a probability measure on $\mathbb{R}^d$ with finite relative entropy $\mathrm{KL}(q \,\|\, \gamma^d) < \infty$, and let $q_t$ ($t \ge 0$) be the time-$t$ marginal of the forward Ornstein–Uhlenbeck process $dX_t = -X_t\, dt + \sqrt{2}\, dW_t$ started from $q$.

Then for every $t \ge 0$,

$$
\mathrm{KL}(q_t \,\|\, \gamma^d) \le e^{-2t}\,\mathrm{KL}(q \,\|\, \gamma^d).
$$

## Expansion

Derived here, not stated in this combined form by a cited source: composing the KL contraction with Pinsker's inequality (total variation as the supremum over events) and the Gaussian Talagrand $T_2$ inequality and taking square roots gives $$
\mathrm{TV}(q_t, \gamma^d) \le e^{-t} \sqrt{\frac{1}{2}\, \mathrm{KL}(q \,\|\, \gamma^d)}, \qquad W_2(q_t, \gamma^d) \le e^{-t} \sqrt{2 \, \mathrm{KL}(q \,\|\, \gamma^d)}.
$$

These two bounds control the initialization mismatch when starting reverse-time diffusion from $\gamma^d$ rather than $q_T$.

## Depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Pinsker's inequality for the total variation norm](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-tv-dist-sq-div-two-le-kl-div.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Convergence of the Ornstein–Uhlenbeck process in KL divergence](../sampling-guarantees-for-score-based-diffusion-mo/kl-convergence-of-the-ornstein-uhlenbeck-process.md)

## Proof depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Pinsker's inequality for the total variation norm](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-tv-dist-sq-div-two-le-kl-div.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Convergence of the Ornstein–Uhlenbeck process in KL divergence](../sampling-guarantees-for-score-based-diffusion-mo/kl-convergence-of-the-ornstein-uhlenbeck-process.md)
- [Gross' logarithmic Sobolev inequality](../../../../Probability/concentration-inequalities/transport-cost-inequalities/kl-div-with-density-std-gaussian-le.md)
- [Otto–Villani theorem](../../../../Probability/concentration-inequalities/transport-cost-inequalities/satisfies-talagrand-of-satisfies-log-sob.md)
- [Talagrand's transport inequality for the Gaussian measure](../../../../Probability/concentration-inequalities/talagrand-std-gaussian.md)

## Sources

- D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*, Grundlehren der mathematischen Wissenschaften 348, Springer (2014), Theorems 5.2.1 and 9.6.1. <https://doi.org/10.1007/978-3-319-00227-9>
- M. Talagrand, *Transportation cost for Gaussian and other product measures*, Geometric and Functional Analysis 6(3) (1996), 587–600, Theorem 1.1. <https://doi.org/10.1007/BF02249265>
