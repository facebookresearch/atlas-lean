# Expected sample size of the SPRT via Wald's equation and Kullback–Leibler divergence

For finite mean stopping times, Wald's equation divides the expected stopped log-likelihood ratio by the corresponding positive Kullback–Leibler divergence under the alternative, and divides its negative by the corresponding positive Kullback–Leibler divergence under the null.

**Theorem.** Let $P_0, P_1$ be distinct mutually absolutely continuous probability measures such that the log-likelihood increment $Z_i = \ln(dP_1/dP_0)(X_i)$ is integrable under both $P_0$ and $P_1$, yielding finite positive Kullback–Leibler divergences

$$
D_{\mathrm{KL}}(P_1 \,\|\, P_0) = \mathbb{E}_1[Z_1] \in (0, \infty), \qquad D_{\mathrm{KL}}(P_0 \,\|\, P_1) = -\mathbb{E}_0[Z_1] \in (0, \infty).
$$

For the SPRT stopping time $N$ with boundaries $a < 0 < b$, whenever $\mathbb{E}_1[N] < \infty$ and $\mathbb{E}_0[N] < \infty$:

$$
\mathbb{E}_1[N] = \frac{\mathbb{E}_1[\Lambda_N]}{D_{\mathrm{KL}}(P_1 \,\|\, P_0)}, \qquad \mathbb{E}_0[N] = \frac{-\mathbb{E}_0[\Lambda_N]}{D_{\mathrm{KL}}(P_0 \,\|\, P_1)}.
$$

Let $\alpha$ be the probability under $P_0$ of accepting $P_1$, and $\beta$ the probability under $P_1$ of accepting $P_0$. If $\Lambda_N\in\{a,b\}$ almost surely under $P_1$, the first equality below holds. If it does so almost surely under $P_0$, the second holds.

$$
\mathbb{E}_1[N] = \frac{(1 - \beta)b + \beta a}{D_{\mathrm{KL}}(P_1 \,\|\, P_0)}, \qquad \mathbb{E}_0[N] = \frac{-(1 - \alpha)a - \alpha b}{D_{\mathrm{KL}}(P_0 \,\|\, P_1)}.
$$

**Derivation.** Under $P_j^{\otimes \mathbb{N}}$, the increments $Z_i$ are i.i.d., integrable, and $Z_k$ is independent of $\mathcal{F}_{k-1}$. Because $N$ is an $\mathbb{N}$-valued stopping time with finite mean, Wald's equation gives $\mathbb{E}_j[\Lambda_N] = \mathbb{E}_j[Z_1]\,\mathbb{E}_j[N]$. Since $P_0 \ne P_1$, both Kullback–Leibler divergences are strictly positive, allowing exact division.

## Expansion

Statement prerequisites:

- [Wald's sequential probability ratio test](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-time.md)
- [Wald's equation](../../../../../../Probability/martingales/wald-s-equations/wald-s-equation/wald-equation.md)

Proof prerequisites:

- [Wald's sequential probability ratio test](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-time.md)
- [Wald's equation](../../../../../../Probability/martingales/wald-s-equations/wald-s-equation/wald-equation.md)

## Sources

- A. Wald, "Sequential tests of statistical hypotheses," *Annals of Mathematical Statistics* 16(2) (1945), 117–186, §3. <https://doi.org/10.1214/aoms/1177731118>
- D. Siegmund, *Sequential Analysis: Tests and Confidence Intervals*, Springer, 1985, Ch. II, §2. <https://doi.org/10.1007/978-1-4757-1862-1>
- R. Bogacz, E. Brown, J. Moehlis, P. Holmes, and J. D. Cohen, "The physics of optimal decision making: a formal analysis of models of performance in two-alternative forced-choice tasks," *Psychological Review* 113(4) (2006), 700–765, Appendix A, Eqs. (A10)–(A11) (the zero-overshoot approximations). <https://doi.org/10.1037/0033-295X.113.4.700>
