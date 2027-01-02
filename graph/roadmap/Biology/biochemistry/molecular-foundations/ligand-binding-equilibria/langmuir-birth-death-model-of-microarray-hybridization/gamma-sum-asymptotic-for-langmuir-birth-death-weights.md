# Gamma-sum asymptotic for Langmuir birth–death weights

A rescaled finite sum of rising-factorial weights against geometric decay converges to the scaled lower incomplete gamma integral whenever the upper-index shift vanishes faster than $1/\log N$.

**Setting.** Let $\alpha > 0$ and $\beta > 0$ be real numbers. Fix a natural number $N_0$: let $(\alpha_N)_{N \ge N_0}$ be a real sequence converging to $\alpha$ with $\alpha_N \ge \alpha$ for all $N \ge N_0$ (Rempala and Pawlikowska assume $N_0 \ge 1$ and monotonicity; the statement without those two assumptions is derived here) such that $(\alpha_N - \alpha)\log N \to 0$ as $N \to \infty$, and let $(\beta_N)_{N \ge N_0}$ be a real sequence with $\beta_N \to \beta$ as $N \to \infty$.

**Lemma.** As $N \to \infty$,

$$
N^{-\alpha_N} \sum_{k=0}^N \frac{\Gamma(\alpha_N + k)}{k!} \left(1 - \frac{\beta_N}{N}\right)^k \longrightarrow \int_0^1 x^{\alpha - 1} e^{-\beta x}\,dx = \beta^{-\alpha}\,\Gamma(\alpha, \beta),
$$

where $\Gamma(z)$ is the Euler gamma function and $\Gamma(\alpha, \beta) = \int_0^\beta s^{\alpha - 1} e^{-s}\,ds$ is the lower incomplete gamma function.

## Sources

- Grzegorz A. Rempala and Iwona Pawlikowska, "Limit theorems for hybridization reactions on oligonucleotide microarrays", *Journal of Multivariate Analysis* 99(9) (2008), 2082–2095, <https://doi.org/10.1016/j.jmva.2008.02.014>; section and lemma locators verified in the authors' manuscript arXiv:0802.1192v1 (2008), Section 3 (Lemma 2), <https://doi.org/10.48550/arXiv.0802.1192>.
