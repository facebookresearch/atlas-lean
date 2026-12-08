# The standard marginal cost of public funds at the optimum

Under the hypotheses of [the marginal cost of public funds is one at an optimal linear income tax](marginal-cost-of-public-funds-is-one-at-an-optimal-linear-income-tax.md), let $\bar\lambda = \int \lambda\,dF$, where
$\lambda(n) = \partial v/\partial g > 0$ is the private marginal utility of income, and define the *standard marginal cost of public funds*
$\mathrm{MCF}^s = \eta/\bar\lambda$, the *standard distributional characteristics* $\xi^s_z = -\mathrm{cov}[\lambda, z]/(\bar\lambda \int z\,dF)$ and
$\xi^s_G = -\mathrm{cov}[\lambda, m]/(\bar\lambda \int m\,dF)$, the income-effect elasticity $\varepsilon_{lg} = (1 - t)\,n\,\partial l/\partial g$ with mean $\tilde\varepsilon_{lg} = \int \varepsilon_{lg}\,dF$ and
earnings-weighted mean $\bar\varepsilon_{lg} = \int \varepsilon_{lg}\,z\,dF/\int z\,dF$, and the uncompensated elasticities $\varepsilon^u_{lt} = (\partial l/\partial t)(1 - t)/l$ and
$\varepsilon^u_{lG} = (\partial l/\partial G)\,G/l$ with earnings-weighted means $\bar\varepsilon^u_{lt}$, $\bar\varepsilon^u_{lG}$. Suppose these functions times $z$, and $\lambda z$, $\lambda m$, $\varepsilon_{lg}$, are
integrable. Then

$$\mathrm{MCF}^s = \frac{1}{1 - \frac{t}{1 - t}\,\tilde\varepsilon_{lg}} = \frac{1 - \xi^s_z}{1 + \frac{t}{1 - t}\,\bar\varepsilon^u_{lt}} = \frac{1 - \xi^s_z}{1 - \mathrm{MEB}_t - \frac{t}{1 - t}\,\bar\varepsilon_{lg}},$$

$$(1 - \xi^s_G)\,N \int m\,dF = (1 - \gamma_t\,\bar\varepsilon^u_{lG})\,\mathrm{MCF}^s\,p,$$

where the denominators are nonzero. In particular $\mathrm{MCF}^s < 1$ when $0 < t < 1$ and $\tilde\varepsilon_{lg} < 0$ (leisure a normal good).

Proof: the derivatives of indirect utility are those of the main page: $\partial v/\partial g = \lambda$, $\partial v/\partial t = -\lambda z$, $\partial v/\partial G = \lambda m$. The condition for
$g$ reads $\int (\lambda - \eta + \eta\,t\,n\,\partial l/\partial g)\,dF = 0$, that is $\bar\lambda = \eta\big(1 - \frac{t}{1 - t}\tilde\varepsilon_{lg}\big)$, which gives the first expression (the factor is
positive since $\bar\lambda, \eta > 0$). In the condition for $t$, $\int \lambda z\,dF = \bar\lambda \int z\,dF\,(1 - \xi^s_z)$ and $t\,n\,\partial l/\partial t = \frac{t}{1 - t}\varepsilon^u_{lt}\,z$, so

$$\bar\lambda(1 - \xi^s_z) = \eta\big(1 + \frac{t}{1 - t}\bar\varepsilon^u_{lt}\big)$$

after dividing by $\int z\,dF > 0$; this gives the second expression. Multiplying the compensated
response

$$\partial l^c/\partial t = \partial l/\partial t + n\,l\,\partial l/\partial g$$

by $(1 - t)/l$ gives $\varepsilon^u_{lt} = \varepsilon^c_{lt} - \varepsilon_{lg}$, so

$$\bar\varepsilon^u_{lt} = \bar\varepsilon^c_{lt} - \bar\varepsilon_{lg},$$

and with
$\mathrm{MEB}_t = -\frac{t}{1 - t}\bar\varepsilon^c_{lt}$ (see [the marginal excess burden of the income tax](marginal-excess-burden-of-the-income-tax.md)) this is the third. In the condition for $G$,
$\int \lambda m\,dF = \bar\lambda \int m\,dF\,(1 - \xi^s_G)$ and $t\,n\,\partial l/\partial G = \frac{t}{G}\varepsilon^u_{lG}\,z$, so

$$N\bar\lambda(1 - \xi^s_G)\int m\,dF + \frac{N\eta\,t}{G}\bar\varepsilon^u_{lG}\int z\,dF = p\,\eta;$$

dividing by $\bar\lambda$ and writing $N t \int z\,dF/G = \gamma_t\,p$ gives the last formula. Finally, if $0 < t < 1$ and $\tilde\varepsilon_{lg} < 0$, the first denominator exceeds $1$.

## Depends on

- [The marginal cost of public funds is one at an optimal linear income tax](marginal-cost-of-public-funds-is-one-at-an-optimal-linear-income-tax.md)

## Proof depends on

- [The marginal cost of public funds is one at an optimal linear income tax](marginal-cost-of-public-funds-is-one-at-an-optimal-linear-income-tax.md)
- [The marginal excess burden of the income tax](marginal-excess-burden-of-the-income-tax.md)

## Sources

- Bas Jacobs, "The marginal cost of public funds is one at the optimal tax system", *International Tax and Public Finance* 25(4) (2018), 883–912, <https://doi.org/10.1007/s10797-017-9481-0>, Section 3.2, Definitions 5–7 (equations (27)–(29)) and Proposition 4 (equations (30)–(33)) with its proof, with the
  consumption tax normalized to zero. The source writes the three expressions as the marginal costs of funds of the lump-sum tax and the
  income tax; this page states them as expressions for $\mathrm{MCF}^s$ at the policy. The sign conditions for $\mathrm{MCF}^s < 1$ are stated as hypotheses.
