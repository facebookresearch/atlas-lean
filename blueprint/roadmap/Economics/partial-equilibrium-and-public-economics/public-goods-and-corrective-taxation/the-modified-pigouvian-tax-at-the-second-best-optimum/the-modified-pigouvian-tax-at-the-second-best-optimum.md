# The modified Pigouvian tax at the second-best optimum

In the [linear-tax economy with a polluting good](../linear-tax-economy-with-a-polluting-good/linear-tax-economy-with-a-polluting-good.md), consider a policy $(T, t, \tau, E)$ with $t < 1$, $1 + \tau > 0$ and
multipliers $\eta > 0$ and $\mu$, and write $m_n = u_E/u_c$ at individual $n$'s choice. Suppose that:

1. $u$ is differentiable, and for every $n$ the choice $(c_n, q_n, l_n)$ is interior, satisfying $u_q = (1 + \tau)\,u_c$ and $u_l = -(1 - t)\,n\,u_c$;
   the partial maps of $l_n$ and $q_n$ in each of $T$, $t$, $\tau$ and $E$ are differentiable at the policy, and $\lambda_n = \partial v_n/\partial T$;
2. the first-order conditions of the government's Lagrangian with respect to $T$, $t$, $\tau$ and $E$ hold in the form

    $$\int \Big(\Psi'\frac{\partial v_n}{\partial T} - \eta + \eta t n\frac{\partial l_n}{\partial T} + (\eta\tau - \alpha\mu)\frac{\partial q_n}{\partial T}\Big)dF = 0, \qquad
    \int \Big(\Psi'\frac{\partial v_n}{\partial t} + \eta z_n + \eta t n\frac{\partial l_n}{\partial t} + (\eta\tau - \alpha\mu)\frac{\partial q_n}{\partial t}\Big)dF = 0,$$

    $$\int \Big(\Psi'\frac{\partial v_n}{\partial \tau} + \eta q_n + \eta t n\frac{\partial l_n}{\partial \tau} + (\eta\tau - \alpha\mu)\frac{\partial q_n}{\partial \tau}\Big)dF = 0, \qquad
    \int \Big(\Psi'\frac{\partial v_n}{\partial E} + \eta t n\frac{\partial l_n}{\partial E} + (\eta\tau - \alpha\mu)\frac{\partial q_n}{\partial E}\Big)dF = \frac{\mu}{N},$$

    with integrable integrands;

3. the functions $z_n$, $q_n$, $m_n$, $\lambda^*_n z_n$, $\lambda^*_n q_n$, $\lambda^*_n m_n$ and $\varepsilon_{xj} z_n$, $\gamma_n \varepsilon_{qj} z_n$ for $x = l, q$ and $j = t, \tau, E$ are integrable.

Then

$$\mathrm{MCF} = 1,$$

$$\xi_l = \frac{t}{1 - t}\big(-\bar\varepsilon_{lt}\big) + \frac{\tau - \alpha\mu/\bar\lambda^*}{1 + \tau}\big(-\overline{\gamma\varepsilon_{qt}}\big),$$

$$\xi_q = \frac{t}{1 - t}\Big(-\frac{\bar\varepsilon_{l\tau}}{\bar\gamma}\Big) + \frac{\tau - \alpha\mu/\bar\lambda^*}{1 + \tau}\Big(-\frac{\overline{\gamma\varepsilon_{q\tau}}}{\bar\gamma}\Big),$$

$$(1 - \xi_E)\,N \int \frac{u_E}{u_c}\,dF = \frac{\mu}{\eta} + \delta N\Big(\frac{t}{1 - t}\big(-\bar\varepsilon_{lE}\big) + \frac{\tau - \alpha\mu/\bar\lambda^*}{1 + \tau}\big(-\overline{\gamma\varepsilon_{qE}}\big)\Big).$$

## Proof

*Derivatives of indirect utility.* Fix $n$; $v_n = u(c, q, l, E)$ with $c = (1 - t)\,n\,l + T - (1 + \tau)\,q$, $l = l_n$ and $q = q_n$. Along each policy
variable the map to $(c, q, l, E)$ is differentiable, by the [product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md), the
[sum rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md), the [difference rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md), the
[constant](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md) and the [identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md), so the
[chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md) applies. In each derivative the terms in the responses of $l$ and $q$ carry the
factors $u_c (1 - t) n + u_l$ and $u_q - (1 + \tau) u_c$, which vanish by the conditions of hypothesis 1. Hence $\partial v_n/\partial T = u_c$, so
$\lambda_n = u_c$, and $\partial v_n/\partial t = -\lambda_n z_n$, $\partial v_n/\partial\tau = -\lambda_n q_n$ and $\partial v_n/\partial E = u_E = \lambda_n m_n$.

*MCF.* The condition for $T$ reads $\int (\lambda^*_n - \eta)\,dF = 0$, so $\bar\lambda^* = \eta$ and $\mathrm{MCF} = \eta/\bar\lambda^* = 1$.

*Income tax.* By the Slutsky equations of the model,

$$\partial x_n/\partial t = \partial x^*_n/\partial t - z_n\,\partial x_n/\partial T$$

for $x = l, q$, so the integrand of the
condition for $t$ is

$$-z_n \lambda^*_n + \eta z_n + \eta t n\,\partial l^*_n/\partial t + (\eta\tau - \alpha\mu)\,\partial q^*_n/\partial t.$$

Here $n\,\partial l^*_n/\partial t = \varepsilon_{lt} z_n/(1 - t)$ and,
since $q_n = \gamma_n (1 - t) z_n/(1 + \tau)$, $\partial q^*_n/\partial t = \gamma_n \varepsilon_{qt} z_n/(1 + \tau)$. With

$$\int \lambda^*_n z_n\,dF = \mathrm{cov}[\lambda^*_n, z_n] + \bar\lambda^*\bar z$$

and
$\bar\lambda^* = \eta$, the condition becomes

$$-\mathrm{cov}[\lambda^*_n, z_n] + \eta\frac{t}{1 - t}\int \varepsilon_{lt} z_n\,dF + \frac{\eta\tau - \alpha\mu}{1 + \tau}\int \gamma_n \varepsilon_{qt} z_n\,dF = 0;$$

dividing by $\eta\bar z = \bar\lambda^*\bar z > 0$
gives the formula for $\xi_l$.

*Pollution tax.* In the same way, with

$$\partial x_n/\partial\tau = \partial x^*_n/\partial\tau - q_n\,\partial x_n/\partial T,$$

$n\,\partial l^*_n/\partial\tau = \varepsilon_{l\tau} z_n/(1 + \tau)$ and
$\partial q^*_n/\partial\tau = \varepsilon_{q\tau} q_n/(1 + \tau)$, the condition for $\tau$ becomes

$$-\mathrm{cov}[\lambda^*_n, q_n] + \frac{\eta t}{1 + \tau}\int \varepsilon_{l\tau} z_n\,dF + \frac{\eta\tau - \alpha\mu}{1 + \tau}\int \varepsilon_{q\tau} q_n\,dF = 0.$$

Since
$\bar q = \frac{1 - t}{1 + \tau}\,\bar\gamma\,\bar z$ and

$$\int \varepsilon_{q\tau} q_n\,dF = \frac{1 - t}{1 + \tau}\,\overline{\gamma\varepsilon_{q\tau}}\,\bar z,$$

dividing by $\eta\bar q > 0$ gives the formula for
$\xi_q$; in particular $\bar\gamma > 0$.

*Environmental quality.* With

$$\partial x_n/\partial E = \partial x^*_n/\partial E + m_n\,\partial x_n/\partial T,$$

the integrand of the condition for $E$ is

$$\lambda^*_n m_n + \eta t n\,\partial l^*_n/\partial E + (\eta\tau - \alpha\mu)\,\partial q^*_n/\partial E,$$

where $n\,\partial l^*_n/\partial E = \varepsilon_{lE} z_n/E$ and

$$\partial q^*_n/\partial E = \gamma_n (1 - t)\,\varepsilon_{qE} z_n/((1 + \tau) E).$$

Since $\int \lambda^*_n m_n\,dF = \eta\,(1 - \xi_E)\,\bar m$ and $\bar z/E = \delta/(1 - t)$, multiplying the
condition by $N/\eta$ gives the last formula.

## Depends on

- [The linear-tax economy with a polluting good](../linear-tax-economy-with-a-polluting-good/linear-tax-economy-with-a-polluting-good.md)

## Proof depends on

- [Chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md)
- [Product rule for derivatives in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)
- [Sum rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md)
- [Difference rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md)
- [Derivative of a constant function](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md)
- [Derivative of the identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md)

## Sources

- Bas Jacobs and Ruud A. de Mooij, "Pigou meets Mirrlees: On the irrelevance of tax distortions for the second-best Pigouvian tax", *Journal of Environmental Economics and Management* 71 (2015), 90–108, <https://doi.org/10.1016/j.jeem.2015.01.003>, section "Optimal linear taxation": the first-order conditions (9)–(12), the Slutsky equations after (12), and
  Proposition 2 (second-best full optimum), equations (21)–(24), with its proof. The source states the first-order conditions after using
  the derivatives of indirect utility; this page derives those derivatives from the individual's first-order conditions, stated with an
  interior choice and differentiable responses as hypotheses. The source assumes an interior solution of the optimal tax problem at which
  the second-order conditions hold (footnote 12); only the first-order conditions are used here.
