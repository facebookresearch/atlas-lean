# Incomplete-markets economy with nominal rigidities

A unit continuum of ex ante identical households $h$ maximize

$$\mathbb{E}_0\sum_t\beta^t\bigl[c_{h,t}^{1-\gamma}/(1 - \gamma) - \ell_{h,t}^{1+\psi}/(1 + \psi)\bigr].$$

Each has idiosyncratic productivity $z_{h,t}$ following a Markov chain with
transition probabilities $\Pr(z' \mid z)$, and the initial cross-section of $z$ is the chain's ergodic distribution $\Gamma^z$. A household earns $W_tz_{h,t}\ell_{h,t}$,
receives an equal dividend share $D_t$, pays the tax $\tau_t\bar\tau(z_{h,t})$, and trades a real bond with return $r_t$ subject to

$$c_{h,t} + \frac{b_{h,t+1}}{1 + r_t} = b_{h,t} + W_tz_{h,t}\ell_{h,t} - \tau_t\bar\tau(z_{h,t}) + D_t,\qquad b_{h,t+1} \ge 0 .$$

Its policy rules are $c_t(b, z)$, $g_t(b, z)$ (bonds) and $\ell_t(b, z)$, and the distribution $\Gamma_t$ of households over $(b, z)$ evolves by

$$\Gamma_{t+1}(\mathcal B, z') = \int_{\{g_t(b, z)\in\mathcal B\}}\Pr(z' \mid z)\,d\Gamma_t(b, z).$$

A competitive final-good firm produces $Y_t = \bigl(\int_0^1y_{j,t}^{1/\mu}dj\bigr)^\mu$, $\mu > 1$, from intermediates produced one-for-one from labor, $y_{j,t} = n_{j,t}$. Each
intermediate firm faces demand $y_{j,t} = (p_{j,t}/P_t)^{\mu/(1-\mu)}Y_t$ with $P_t = \bigl(\int_0^1p_{j,t}^{1/(1-\mu)}dj\bigr)^{1-\mu}$. A firm can reset its price with probability $\theta$ each
period, and a resetting firm chooses $p^*_t$ to maximize

$$\sum_{s\ge t}\beta^{s-t}(1 - \theta)^{s-t}\bigl(\frac{p^*_t}{P_s}y_{j,s} - W_sn_{j,s}\bigr).$$

The government keeps real debt $B$ constant, with

$$\frac{B}{1 + r_t} + \sum_z\Gamma^z(z)\,\tau_t\bar\tau(z) = B,$$

and $1 + r_t = (1 + i_t)/(1 + \pi_{t+1})$.

**Aggregation.** Let $N_t = \int n_{j,t}dj$, $L_t = \int z\,\ell_t(b, z)\,d\Gamma_t$ and $S_t = \int_0^1(p_{j,t}/P_t)^{\mu/(1-\mu)}dj$. If labor and bond markets clear, $L_t = N_t$ and
$\int g_t\,d\Gamma_t = B$, and dividends are $D_t = Y_t - W_tN_t$, then:

1. $S_tY_t = N_t$;
2. It holds that

    $$1 + \pi_t = \Bigl(\dfrac{1 - \theta}{1 - \theta(p^*_t/P_t)^{1/(1-\mu)}}\Bigr)^{1-\mu}$$

    and

    $$S_{t+1} = (1 - \theta)S_t(1 + \pi_{t+1})^{-\mu/(1-\mu)} + \theta(p^*_{t+1}/P_{t+1})^{\mu/(1-\mu)};$$

3. $C_t = Y_t$, where $C_t = \int c_t(b, z)\,d\Gamma_t$.

*Proof.* Part 1: integrate $n_{j,t} = y_{j,t} = (p_{j,t}/P_t)^{\mu/(1-\mu)}Y_t$ over $j$.

Part 2: a fraction $\theta$ of firms reset to $p^*_t$, and the rest keep last period's prices, whose distribution is that of $P_{t-1}$-relative prices. So

$$P_t^{1/(1-\mu)} = (1 - \theta)P_{t-1}^{1/(1-\mu)} + \theta(p^*_t)^{1/(1-\mu)} .$$

Divide by $P_t^{1/(1-\mu)}$ and solve for $(1 + \pi_t)^{1/(1-\mu)} = P_t^{1/(1-\mu)}/P_{t-1}^{1/(1-\mu)}$. The same split of
firms in the integral defining $S_{t+1}$ gives its recursion.

Part 3: integrate the budget constraints over households. Since $\int b_{h,t}\,d\Gamma_t = \int b_{h,t+1}\,d\Gamma_t = B$ and the cross-section of $z$ is $\Gamma^z$,

$$C_t + \frac{B}{1 + r_t} = B + W_tL_t - \sum_z\Gamma^z(z)\tau_t\bar\tau(z) + D_t .$$

The government constraint cancels the bond and tax terms, and $L_t = N_t$ with $D_t = Y_t - W_tN_t$ gives $C_t = Y_t$. $\square$

An *equilibrium* consists of decision rules and value functions solving the household problem, distributions evolving as above, and aggregate
sequences satisfying the reset-price condition, the aggregation relations, market clearing, the government budget and a monetary policy rule. The
source specifies the policy experiments, calibration and computation separately. Its numerical results on the power of forward guidance in this
economy are held as outputs of its computation. The source's statement that, with complete markets and after linearization, this economy
reduces to the [three-equation model](three-equation-new-keynesian-model-with-a-real-rate-rule.md) is not stated here.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. McKay, E. Nakamura and J. Steinsson, "The power of forward guidance revisited", *American Economic Review* 106(10):3133–3158, 2016, <https://doi.org/10.1257/aer.20150063>, Section II.A–C, equations (4)–(16) (printed pp.3140–3143).
