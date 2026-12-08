# Range bounds and chi-square null asymptotics for PAC estimators

Tort's modulation index ranges over $[0, 1]$ with exact boundary characterizations, and under i.i.d. phase-amplitude independence both scaled Tort MI and squared Canolty MVL converge in distribution to explicit chi-square null laws.

**Theorem.** Fix $B \ge 2$ equal phase bins.

1. **Exact range and boundaries of Tort MI:** For any valid amplitude-phase profile $P$ ($P_b \ge 0$, $\sum_{b=1}^B P_b = 1$), $0 \le \operatorname{MI} \le 1$, with $\operatorname{MI} = 0$ if and only if $\bar{A}_1 = \dots = \bar{A}_B$ (uniform amplitude across phase bins), and $\operatorname{MI} = 1$ if and only if $P_b = 1$ for a single bin $b$ and $0$ for all others.
2. **Asymptotic null distributions under i.i.d. independence:** Suppose $(\phi_L(t), A_H(t))_{t=1}^T$ are i.i.d. pairs with $\phi_L(t)$ independent of $A_H(t)$, $\phi_L(t) \sim \operatorname{Uniform}(-\pi, \pi)$, and $A_H(t) \ge 0$ having finite positive mean $\mu_A = \mathbb{E}[A_H] > 0$ and finite positive variance $\sigma_A^2 = \operatorname{Var}(A_H) > 0$. Then as $T \to \infty$:

$$
\frac{2 T \mu_A^2}{\sigma_A^2}\,(\log B)\,\operatorname{MI} \xrightarrow{d} \chi^2_{B-1}, \qquad \frac{2 T}{\mathbb{E}[A_H^2]}\,\operatorname{MVL}^2 \xrightarrow{d} \chi^2_2.
$$

**Proof sketch.** Part 1 follows from $D_{\mathrm{KL}}(P \| U_B) = \log B - H(P)$ and $0 \le H(P) \le \log B$ with equality at point masses and $U_B$ respectively. For part 2, each bin count satisfies $n_b / T \to 1/B$ a.s., so the normalized bin-mean deviations $\delta_b = (\bar{A}_b - \mu_A) / \mu_A$ satisfy $\sqrt{T \mu_A^2 / (B \sigma_A^2)}\,\delta \xrightarrow{d} \mathcal{N}(0, I_B)$. Expanding $P_b = \frac{1 + \delta_b}{B(1 + \bar{\delta})} = \frac{1}{B}(1 + \delta_b - \bar{\delta}) + O_p(T^{-1})$ and $D_{\mathrm{KL}}(P \| U_B) = \frac{1}{2B}\sum_{b=1}^B (\delta_b - \bar{\delta})^2 + o_p(T^{-1})$ gives $\frac{2 T \mu_A^2}{\sigma_A^2} D_{\mathrm{KL}}(P \| U_B) \xrightarrow{d} \sum_{b=1}^B (Z_b - \bar{Z})^2 \sim \chi^2_{B-1}$. For MVL, the vector $(A_H(t)\cos\phi_L(t), A_H(t)\sin\phi_L(t))^{\mathsf{T}}$ has mean $0$ and covariance $\frac{1}{2}\mathbb{E}[A_H^2]\,I_2$, so the bivariate CLT gives $\frac{2 T}{\mathbb{E}[A_H^2]}\operatorname{MVL}^2 \xrightarrow{d} \chi^2_2$.

## Depends on

- [Phase-amplitude coupling: mean vector length and Tort modulation index](phase-amplitude-coupling-modulation-index.md)
- [Chi-square distribution](../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [Phase-amplitude coupling: mean vector length and Tort modulation index](phase-amplitude-coupling-modulation-index.md)
- [Chi-square distribution](../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md)
- [Multivariate central limit theorem](../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)

## Sources

- A. B. L. Tort, R. Komorowski, H. Eichenbaum and N. Kopell, "Measuring phase-amplitude coupling between neuronal oscillations of different frequencies", *Journal of Neurophysiology* 104(2) (2010), 1195–1210, Equations (1)–(3) (part 1 range and boundary properties of MI), [doi:10.1152/jn.00106.2010](https://doi.org/10.1152/jn.00106.2010).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 3.1 and Sections 17.1–17.2 (delta method, quadratic forms in normal vectors, and Pearson/KL chi-square null asymptotics for part 2).
- K. V. Mardia and P. E. Jupp, *Directional Statistics*, Wiley, 2000, Section 6.3.1 (Rayleigh/MVL bivariate-CLT chi-square limit for part 2), [doi:10.1002/9780470316979](https://doi.org/10.1002/9780470316979).
