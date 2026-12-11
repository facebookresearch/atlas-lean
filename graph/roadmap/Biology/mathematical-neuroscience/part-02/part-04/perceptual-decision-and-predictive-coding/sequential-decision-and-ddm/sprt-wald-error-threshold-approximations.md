# Wald error-rate threshold bounds for the sequential probability ratio test

For Wald's sequential probability ratio test stopping almost surely at log-thresholds $a < 0 < b$, the Type I and Type II error probabilities satisfy exact reciprocal threshold bounds that become equalities when the boundaries are hit with zero overshoot.

**Theorem.** Let $P_0, P_1$ be distinct mutually absolutely continuous probability measures and consider Wald's sequential probability ratio test for i.i.d. observations with law $P_0$ or $P_1$, with log-likelihood boundaries $a < 0 < b$ and stopping time $N$. Assume $P_0(N < \infty) = P_1(N < \infty) = 1$, and write $\alpha = P_0(\Lambda_N \ge b)$ for the Type I error probability and $\beta = P_1(\Lambda_N \le a)$ for the Type II error probability (with $\alpha, \beta \in (0, 1)$). Then

$$
\alpha \le e^{-b}(1 - \beta), \qquad \beta \le e^{a}(1 - \alpha),
$$

equivalently $e^b \le (1 - \beta)/\alpha$ and $e^a \ge \beta / (1 - \alpha)$, and therefore $\alpha + \beta < 1$. When the stopped log-likelihood ratio $\Lambda_N$ equals $a$ or $b$ almost surely (zero overshoot), both inequalities hold with exact equality:

$$
b = \ln\frac{1 - \beta}{\alpha}, \qquad a = \ln\frac{\beta}{1 - \alpha}.
$$

**Derivation.** Wald's acceptance inequalities directly state

$$
P_1(N < \infty, \Lambda_N \ge b) \ge e^b P_0(N < \infty, \Lambda_N \ge b), \qquad P_1(N < \infty, \Lambda_N \le a) \le e^a P_0(N < \infty, \Lambda_N \le a).
$$

Because $P_j(N < \infty) = 1$, the two terminal events partition the probability space up to a null set, so $P_1(\Lambda_N \ge b) = 1 - \beta$ and $P_0(\Lambda_N \le a) = 1 - \alpha$. Substituting gives the bounds and $\alpha + \beta \le (1 - \alpha)e^a + (1 - \beta)e^{-b}$, which strictly separates $\alpha + \beta < 1$ because $e^a < 1 < e^b$.

## Expansion

Statement prerequisites:

- [Wald's sequential probability ratio test](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-time.md)
- [Wald's inequality on the acceptance of the alternative](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-accept-one-ge.md)
- [Wald's inequality on the acceptance of the null hypothesis](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-accept-zero-le.md)

Proof prerequisites:

- [Wald's sequential probability ratio test](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-time.md)
- [Wald's inequality on the acceptance of the alternative](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-accept-one-ge.md)
- [Wald's inequality on the acceptance of the null hypothesis](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-accept-zero-le.md)

## Sources

- A. Wald, "Sequential tests of statistical hypotheses," *Annals of Mathematical Statistics* 16(2) (1945), 117–186, §3. <https://doi.org/10.1214/aoms/1177731118>
- R. Bogacz, E. Brown, J. Moehlis, P. Holmes, and J. D. Cohen, "The physics of optimal decision making: a formal analysis of models of performance in two-alternative forced-choice tasks," *Psychological Review* 113(4) (2006), 700–765, Appendix A, "Thresholds for the SPRT", Eqs. (A7)–(A9). <https://doi.org/10.1037/0033-295X.113.4.700>
