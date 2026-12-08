# Sentiment shocks with imperfect communication

In the setting of [perfect communication rules out extrinsic fluctuations](perfect-communication-rules-out-extrinsic-fluctuations.md), with $K = 1$, let $a_i = \log A_i \sim N(0, \sigma_A^2)$ independently across islands, and in a period $t$ let the
extrinsic shock be $\xi_t \sim N(0, \sigma_\xi^2)$. Island $i$, matched with $j = m(i)$, observes its own productivity and the signals

$$x_{1i} = a_j + u_{1i},\qquad x_{2i} = x_{1j} + \xi_t + u_{2i},$$

with independent noises $u_{1i} \sim N(0, \sigma_{u1}^2)$ and $u_{2i} \sim N(0, \sigma_{u2}^2)$, all variances positive. Write $\gamma_1 = \sigma_{u1}/\sigma_A$, $\gamma_2 = \sigma_{u2}/\sigma_A$, $\gamma_\xi = \sigma_\xi/\sigma_A$, $S = \gamma_1^2 + \gamma_2^2 + \gamma_\xi^2$,
$k_1 = \gamma_1^2/S$ and $k_\xi = \gamma_\xi^2/S$. A *log-linear equilibrium* is a solution of the best-response condition (8) of the form

$$\log y_i = \varphi_0 + \varphi_aa_i + \varphi_1x_{1i} + \varphi_2x_{2i} .$$

**Proposition 3, for log-linear equilibria.**

1. There is exactly one log-linear equilibrium. Its coefficients satisfy $\varphi_a, \varphi_1, \varphi_2 > 0$ and $(1 - \vartheta)\varphi_a < 1$.
2. In it, the expected terms of trade are, with $\psi_a, \psi_1, \psi_2 > 0$,

    $$\mathbb E_i[\log p_i] = \psi_0 - \psi_aa_i + \psi_1x_{1i} + \psi_2x_{2i} .$$

3. Aggregate output and average expectations are increasing linear functions of the extrinsic shock: $\log Y = c_Y + \varphi_2\xi_t$, and $\log B = c_B + (\varphi_2/\alpha)\xi_t$
    for constants $c_Y$ and $c_B$.

The source states Proposition 3 for the equilibrium of this example and obtains it by guessing and verifying a log-linear form. The page assumes log-linear strategies.

## Depends on

- [Perfect communication rules out extrinsic fluctuations](perfect-communication-rules-out-extrinsic-fluctuations.md)

## Proof depends on

- [Normal–Normal conjugacy with known variance](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/posterior-gaussian-likelihood-gaussian-r.md)
## Sources

- G.-M. Angeletos and J. La'O, "Sentiments", *Econometrica* 81(2):739–779, 2013, <https://doi.org/10.3982/ecta10008>, Section 4, the example and Proposition 3 (pp.751–752), and Appendix A, the proof of Proposition 3 with (17)–(21) (pp.769–771).
