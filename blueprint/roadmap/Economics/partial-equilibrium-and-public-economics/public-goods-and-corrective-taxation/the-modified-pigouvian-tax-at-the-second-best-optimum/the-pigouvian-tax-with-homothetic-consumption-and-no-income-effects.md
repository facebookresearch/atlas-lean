# The Pigouvian tax with homothetic consumption and no income effects

Under the hypotheses of [the modified Pigouvian tax at the second-best optimum](the-modified-pigouvian-tax-at-the-second-best-optimum.md), suppose that utility has the form
$u(c, q, l, E) = \upsilon(c, q) - h(l) + \Gamma(E)$, where $\upsilon$ is twice continuously differentiable and homogeneous of degree one on $(0, \infty)^2$ with
$\upsilon_c, \upsilon_q > 0$ and $\upsilon_{cq} \ne 0$ there, $h$ is twice continuously differentiable with $h'' > 0$, and $\Gamma$ is differentiable; that every individual's
choice has $c_n, q_n > 0$; and that full income $I_n = (1 - t)\,z_n + T$ satisfies $\int I_n\,dF > 0$. Then the corrective tax is the Pigouvian rate and
environmental quality follows the Samuelson rule:

$$\tau = \frac{\alpha\mu}{\bar\lambda^*} = \frac{\alpha\mu}{\eta}, \qquad N \int \frac{u_E}{u_c}\,dF = \frac{\mu}{\eta}.$$

## Proof

*Consumption.* By homogeneity, $\upsilon_c$ and $\upsilon_q$ are homogeneous of degree zero, so they are functions of $r = q/c$, and Euler's relation for
$\upsilon_q$ gives $\upsilon_{qc} + r\,\upsilon_{qq} = 0$ at $(1, r)$. Writing $m(r) = \upsilon_q(1, r)\cdot\upsilon_c(1, r)^{-1}$, the [chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md), the
[derivative of a real power](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-real-power.md) with exponent $-1$ (as $\upsilon_c > 0$) and the
[product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md) give the derivative

$$m'(r) = -\upsilon_{cq}(\upsilon_c + r\upsilon_q)/(r\,\upsilon_c^2) \ne 0.$$

So $m$ is strictly monotone and continuous, and the first-order condition $m(r) = 1 + \tau$
determines one ratio $r(\tau)$ for every individual; by the [derivative of a local inverse](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-local-inverse.md), $r'(\tau) = 1/m'(r(\tau))$. With
$a(\tau) = r/(1 + r(1 + \tau))$, the budget $c + (1 + \tau)q = I_n$ gives $q_n = a(\tau)\,I_n$, the same coefficient for everyone, and
$a' + a^2 = r'/(1 + r(1 + \tau))^2 \ne 0$. Also $\varphi(\tau) = \upsilon_c(1, r(\tau))$ is the common marginal utility of income, and by the chain rule and the formula for
$m'$, $\varphi'/\varphi = -a$.

*Labour.* The first-order condition $h'(l) = (1 - t)\,n\,\varphi(\tau)$ determines $l_n$ through the local inverse of $h'$; it involves neither $T$ nor $E$. So
$\partial l_n/\partial T = \partial l_n/\partial E = 0$, the compensated labour responses equal the uncompensated ones, $\partial l^*_n/\partial E = 0$, and differentiating the condition gives
$\partial l_n/\partial\tau = (1 - t)\,a\,\partial l_n/\partial t$ (both equal multiples of $(h''(l_n))^{-1}$, with $\varphi'/\varphi = -a$).

*Compensated consumption responses.* From $q_n = a I_n$, $\partial q_n/\partial T = a$, and the Slutsky equations of the [model](../linear-tax-economy-with-a-polluting-good/linear-tax-economy-with-a-polluting-good.md) give
$\partial q^*_n/\partial t = a(1 - t)\,n\,\partial l^*_n/\partial t$ and

$$\partial q^*_n/\partial\tau = a(1 - t)\,n\,\partial l^*_n/\partial\tau + (a' + a^2)\,I_n.$$

*The tax conditions.* As on the main page, $\bar\lambda^* = \eta$, and the conditions for $t$ and $\tau$ read, with $B = \eta t + (\eta\tau - \alpha\mu)\,a(1 - t)$,

$$-\mathrm{cov}[\lambda^*_n, z_n] + \int B\,n\,\frac{\partial l^*_n}{\partial t}\,dF = 0, \qquad
-\mathrm{cov}[\lambda^*_n, q_n] + \int B\,n\,\frac{\partial l^*_n}{\partial\tau}\,dF + (\eta\tau - \alpha\mu)(a' + a^2)\int I_n\,dF = 0.$$

Since $q_n = a((1 - t)z_n + T)$ with $T$ common,

$$\mathrm{cov}[\lambda^*_n, q_n] = a(1 - t)\,\mathrm{cov}[\lambda^*_n, z_n],$$

and

$$n\,\partial l^*_n/\partial\tau = a(1 - t)\,n\,\partial l^*_n/\partial t.$$

Subtracting $a(1 - t)$ times the
first condition from the second leaves $(\eta\tau - \alpha\mu)(a' + a^2)\int I_n\,dF = 0$, so $\eta\tau = \alpha\mu$, that is $\tau = \alpha\mu/\eta = \alpha\mu/\bar\lambda^*$.

*Environmental quality.* $u_E/u_c = \Gamma'(E)/\varphi(\tau)$ is the same for everyone, so $\xi_E = 0$; $\varepsilon_{lE} = 0$; and $\tau = \alpha\mu/\bar\lambda^*$ makes the coefficient of
$\overline{\gamma\varepsilon_{qE}}$ vanish. The environmental-quality formula of the main page becomes $N \int u_E/u_c\,dF = \mu/\eta$.

## Depends on

- [The modified Pigouvian tax at the second-best optimum](the-modified-pigouvian-tax-at-the-second-best-optimum.md)

## Proof depends on

- [The modified Pigouvian tax at the second-best optimum](the-modified-pigouvian-tax-at-the-second-best-optimum.md)
- [The linear-tax economy with a polluting good](../linear-tax-economy-with-a-polluting-good/linear-tax-economy-with-a-polluting-good.md)
- [Derivative of a local inverse](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-local-inverse.md)
- [Product rule for derivatives in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)
- [Derivative of a real power](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-real-power.md)
- [Chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md)

## Sources

- Bas Jacobs and Ruud A. de Mooij, "Pigou meets Mirrlees: On the irrelevance of tax distortions for the second-best Pigouvian tax", *Journal of Environmental Economics and Management* 71 (2015), 90–108, <https://doi.org/10.1016/j.jeem.2015.01.003>, section "Conditions for first-best rules in second-best", Corollary 1 (preferences (25)) and its proof. The page's proof uses
  the expenditure coefficient $a(\tau)$ of polluting goods, common to all individuals under homothetic consumption preferences, in place of the
  source's elasticity relation, and states $\upsilon_{cq} \ne 0$, interior consumption and $\int I_n\,dF > 0$ as hypotheses.
