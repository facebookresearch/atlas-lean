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

3. Aggregate output and average expectations are increasing linear functions of the extrinsic shock: $\log Y = \varphi_0 + \varphi_2\xi_t$, and $\log B = c_B + (\varphi_2/\alpha)\xi_t$
    for a constant $c_B$.

*Proof.*

- *Reduction.* Under a log-linear strategy, $\log y_j$ is normal given island $i$'s information, with a conditional variance $\sigma_y^2$ that does not depend on that information.
    So the log-normal moment formula gives $\log\mathbb E_i[e^{\eta x_j}] = \eta\mathbb E_i[x_j] + c$ with $c = \eta^2\sigma_y^2/2$, and (8) becomes, up to a constant,

    $$\log y_i = \frac{1 - \alpha}{1 - \vartheta}a_i + \alpha\,\mathbb E_i[\log y_j] .$$

- *Posteriors.* $x_{1i}$ is independent of $x_{2i} - a_i = u_{1j} + \xi_t + u_{2i}$, so $\mathbb E_i[a_j] = x_{1i}/(1 + \gamma_1^2)$, $\mathbb E_i[u_{1j}] = k_1(x_{2i} - a_i)$ and $\mathbb E_i[\xi_t] = k_\xi(x_{2i} - a_i)$, while
    $\mathbb E_i[u_{2j}] = 0$. With $x_{1j} = a_i + u_{1j}$ and $x_{2j} = x_{1i} + \xi_t + u_{2j}$, matching the coefficients of $a_i$, $x_{1i}$ and $x_{2i}$ gives

    $$\varphi_a = \frac{1 - \alpha}{1 - \vartheta} + \alpha\bigl((1 - k_1)\varphi_1 - k_\xi\varphi_2\bigr),\qquad \varphi_1 = \alpha\Bigl(\frac{\varphi_a}{1 + \gamma_1^2} + \varphi_2\Bigr),\qquad \varphi_2 = \alpha(k_1\varphi_1 + k_\xi\varphi_2) .$$

- *Solving.* Since $k_1 + k_\xi < 1$ and $\alpha < 1$, the third equation gives $\varphi_2 = \alpha k_1\varphi_1/(1 - \alpha k_\xi)$, the second then gives

    $$\varphi_1 = \frac{\alpha(1 - \alpha k_\xi)}{(1 + \gamma_1^2)(1 - \alpha k_\xi - \alpha^2k_1)}\varphi_a,$$

    with a positive denominator, and

    $$(1 - k_1)\varphi_1 - k_\xi\varphi_2 = \frac{1 - k_1 - \alpha k_\xi}{1 - \alpha k_\xi}\varphi_1 .$$

    The first equation becomes $\varphi_a = (1 - \alpha)/(1 - \vartheta) + r\varphi_a$ with

    $$r = \frac{\alpha^2(1 - k_1 - \alpha k_\xi)}{(1 + \gamma_1^2)(1 - \alpha k_\xi - \alpha^2k_1)} .$$

    Since

    $$(1 - \alpha k_\xi - \alpha^2k_1) - \alpha(1 - k_1 - \alpha k_\xi) = (1 - \alpha)(1 - \alpha k_\xi + \alpha k_1) > 0,$$

    and $1 - k_1 - \alpha k_\xi > 0$, we get $0 \le r < \alpha < 1$. So the solution is unique, $\varphi_a = (1 - \alpha)/((1 - \vartheta)(1 - r)) > 0$,
    $\varphi_1, \varphi_2 > 0$, and $(1 - \vartheta)\varphi_a = (1 - \alpha)/(1 - r) < 1$.

- *Part 2.* By the source's Proposition 1, up to a constant,

    $$\mathbb E_i[\log p_i] = \frac{1 - \vartheta}{\vartheta}\log y_i - \frac1\vartheta a_i,$$

    so $\psi_a = (1 - (1 - \vartheta)\varphi_a)/\vartheta > 0$ and $\psi_n = \frac{1 - \vartheta}{\vartheta}\varphi_n > 0$ for $n = 1, 2$.

- *Part 3.* In the cross-section given $\xi_t$, $a_i$ and $x_{1i}$ have mean $0$ and $x_{2i}$ has mean $\xi_t$, so $\log Y = \varphi_0 + \varphi_2\xi_t$. By the reduced condition, for a constant $c'$,

    $$\mathbb E_i[\log y_j] = \frac1\alpha\Bigl(\log y_i - c' - \frac{1 - \alpha}{1 - \vartheta}a_i\Bigr),$$

    and averaging gives $\log B$. $\square$

The source states Proposition 3 for "the equilibrium" of this example and obtains it by guessing and verifying a log-linear form, noting that the
type space is not compact here; its existence and uniqueness theorem rests on a contraction over bounded functions, which log-linear strategies are
not, so this page states existence and uniqueness among log-linear strategies. The source's closed forms (19)–(21) are equivalent to the solution
above; the sign of $\psi_a$, which the source checks through limits in $\gamma_2$, and the solution of the coefficient system are this page's own computation.

## Depends on

- [Perfect communication rules out extrinsic fluctuations](perfect-communication-rules-out-extrinsic-fluctuations.md)

## Proof depends on

- [Normal–Normal conjugacy with known variance](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/posterior-gaussian-likelihood-gaussian-r.md)
## Sources

- G.-M. Angeletos and J. La'O, "Sentiments", *Econometrica* 81(2):739–779, 2013, <https://doi.org/10.3982/ecta10008>, Section 4, the example and Proposition 3 (pp.751–752), and Appendix A, the proof of Proposition 3 with (17)–(21) (pp.769–771).
