# Shannon information content of a linear-Gaussian atmospheric sounding

For a linear-Gaussian sounding with prior covariance $S_a$, posterior covariance $\hat S$ and averaging kernel $A$, the information content in nats is $H = \tfrac12 \ln\det(S_a \hat S^{-1}) = -\tfrac12 \ln\det(I - A) = \tfrac12 \sum_i \ln(1 + \lambda_i^2) \ge 0$, with $\lambda_i$ the nonzero singular values of the pre-whitened Jacobian.

**Setting.** Use the linear-Gaussian retrieval of the [averaging kernel page](averaging-kernel-and-degrees-of-freedom-for-signal.md): state $x \in \mathbb{R}^n$, measurement $y = Kx + \varepsilon \in \mathbb{R}^m$ with $n, m \ge 1$, $x \sim \mathcal{N}(x_a, S_a)$ independent of $\varepsilon \sim \mathcal{N}(0, S_e)$, $S_a$ and $S_e$ symmetric positive definite, posterior covariance $\hat S = (K^\top S_e^{-1} K + S_a^{-1})^{-1}$, averaging kernel $A = I_n - \hat S S_a^{-1}$, and $\lambda_1, \dots, \lambda_r$ the nonzero singular values of $\tilde K = S_e^{-1/2} K S_a^{1/2}$ (an empty list when $K = 0$). The information content of the sounding is the mutual information $H = I(x; y)$, measured in nats.

**Theorem.**

$$
H = \frac12 \ln\det\bigl(S_a \hat S^{-1}\bigr) = -\frac12 \ln\det\bigl(I_n - A\bigr) = \frac12 \sum_{i=1}^{r} \ln\bigl(1 + \lambda_i^2\bigr) .
$$

In particular $H \ge 0$, with $H = 0$ exactly when $K = 0$.

**Proof.** Mutual information is unchanged by subtracting the constant means $x_a$ and $K x_a$, so the [mutual information of the Gaussian-input linear Gaussian channel](../../../../InformationTheory/channel-coding/gaussian-mimo-channel/log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-linear-gaussi.md), converted from bits to nats, gives $H = \tfrac12 \ln\bigl(\det(S_e + K S_a K^\top)/\det S_e\bigr) = \tfrac12 \ln\det(I_m + \tilde K \tilde K^\top)$. By Sylvester's determinant identity this equals $\tfrac12 \ln\det(I_n + \tilde K^\top \tilde K) = \tfrac12 \sum_i \ln(1 + \lambda_i^2)$. Next, $S_a \hat S^{-1} = I_n + S_a K^\top S_e^{-1} K$, which is similar (by conjugation with $S_a^{1/2}$) to $I_n + \tilde K^\top \tilde K$, so the determinants agree. Finally $\hat S S_a^{-1} = I_n - A$ gives $\det(S_a \hat S^{-1}) = 1/\det(I_n - A)$.

**Interpretation.** Because $\hat S$ does not depend on $y$, $H$ is also the difference between the prior and posterior differential entropies. Comparing ellipsoids of the same Mahalanobis radius under the prior and posterior laws (so each holds the same probability mass under its own law), the posterior ellipsoid's volume is $e^{-H}$ times the prior one. Each measured direction contributes $\tfrac12 \ln(1 + \lambda_i^2)$ nats here and $\lambda_i^2/(1 + \lambda_i^2)$ to the degrees of freedom for signal on the averaging kernel page.

## Depends on

- [Averaging kernel matrix and degrees of freedom for signal (DOFS)](averaging-kernel-and-degrees-of-freedom-for-signal.md)
- [Mutual information of the Gaussian-input linear Gaussian channel](../../../../InformationTheory/channel-coding/gaussian-mimo-channel/log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-linear-gaussi.md)

## Proof depends on

- [Averaging kernel matrix and degrees of freedom for signal (DOFS)](averaging-kernel-and-degrees-of-freedom-for-signal.md)
- [Mutual information of the Gaussian-input linear Gaussian channel](../../../../InformationTheory/channel-coding/gaussian-mimo-channel/log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-linear-gaussi.md)

## Sources

- C. D. Rodgers, Information content and optimisation of high spectral resolution remote measurements, Adv. Space Res. 21 (1998), 361–367, [DOI:10.1016/S0273-1177(97)00915-0](https://doi.org/10.1016/S0273-1177%2897%2900915-0)
- C. D. Rodgers, Inverse Methods for Atmospheric Sounding: Theory and Practice, World Scientific (2000), Section 2.5, [DOI:10.1142/3171](https://doi.org/10.1142/3171)
