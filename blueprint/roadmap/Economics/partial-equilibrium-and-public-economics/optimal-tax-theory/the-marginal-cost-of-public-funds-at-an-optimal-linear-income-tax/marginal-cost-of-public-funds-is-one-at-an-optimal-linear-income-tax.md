# The marginal cost of public funds is one at an optimal linear income tax

In the [linear-tax economy with a public good](../diamond-marginal-cost-of-public-funds/diamond-marginal-cost-of-public-funds.md), a utilitarian government chooses $(t, g, G)$ to maximize
$N \int u\,dF$ subject to the budget constraint $N \int t\, z(n)\,dF(n) = N g + p\,G$, where $p > 0$ is the cost of a unit of the public good.
Consider a policy $(t, g, G)$ with $t < 1$ and $G > 0$, and a number $\eta > 0$, such that:

1. for every $n$, labor $l(n) > 0$ is an interior choice satisfying the first-order condition $u_c\,(1 - t)\,n + u_l = 0$ at
   $(c(n), l(n), G, n)$, and the maps $t' \mapsto l(t', g, G, n)$, $g' \mapsto l(t, g', G, n)$ and $G' \mapsto l(t, g, G', n)$ are differentiable at
   $t$, $g$ and $G$;
2. the first-order conditions of the Lagrangian

    $$\mathcal{L} = N \int v(t, g, G, n)\,dF(n) + \eta\big(N \int t\, n\, l(n)\,dF(n) - N g - p\,G\big)$$

    hold
    in the form

    $$N \int \Big(\frac{\partial v}{\partial g} - \eta + \eta\, t\, n\,\frac{\partial l}{\partial g}\Big)dF = 0, \qquad
    N \int \Big(\frac{\partial v}{\partial t} + \eta\, z + \eta\, t\, n\,\frac{\partial l}{\partial t}\Big)dF = 0, \qquad
    N \int \Big(\frac{\partial v}{\partial G} + \eta\, t\, n\,\frac{\partial l}{\partial G}\Big)dF = p\,\eta,$$

    with integrable integrands;

3. $\int z\,dF > 0$, and the functions $z$, $m$, $\alpha z$, $\alpha m$, $\varepsilon^c_{lt} z$ and $\varepsilon^c_{lG} z$ defined below are integrable under $F$.

Here $\alpha$ is the Diamond social marginal value of income for this $\eta$, $m(n) = u_G/u_c$ is the marginal willingness to pay for the public
good, and

- the *distributional characteristics* are

    $$\xi_z = -\mathrm{cov}[\alpha, z] \big/ \big(\int \alpha\,dF \int z\,dF\big)$$

    and

    $$\xi_G = -\mathrm{cov}[\alpha, m] \big/ \big(\int \alpha\,dF \int m\,dF\big),$$

    with

    $$\mathrm{cov}[\alpha, y] = \int \alpha y\,dF - \int \alpha\,dF \int y\,dF;$$

- the *compensated responses* are

    $$\partial l^c/\partial t = \partial l/\partial t + n\,l\,\partial l/\partial g$$

    and

    $$\partial l^c/\partial G = \partial l/\partial G - m\,\partial l/\partial g,$$

    the
    *compensated elasticities* are $\varepsilon^c_{lt} = (\partial l^c/\partial t)(1 - t)/l$ and $\varepsilon^c_{lG} = (\partial l^c/\partial G)\,G/l$, and their earnings-weighted averages are

    $$\bar\varepsilon^c_{lt} = \int \varepsilon^c_{lt}\, z\,dF \big/ \int z\,dF$$

    and

    $$\bar\varepsilon^c_{lG} = \int \varepsilon^c_{lG}\, z\,dF \big/ \int z\,dF;$$

- $\mathrm{MEB}_t = -\frac{t}{1 - t}\,\bar\varepsilon^c_{lt}$, and $\gamma_t = N t \int z\,dF \big/ (p\,G)$ is the share of the public good financed by the income tax.

Then:

1. $\int \alpha\,dF = \eta$, so the marginal cost of public funds is $1$;
2. $\mathrm{MEB}_t = \xi_z$;
3. $$(1 - \xi_G)\, N \int m\,dF = (1 - \gamma_t\, \bar\varepsilon^c_{lG})\, p.$$

## Proof

*Derivatives of indirect utility.* Fix $n$ and write $v = u(c, l, G, n)$ with $c = (1 - t)\,n\,l + g$ and $l = l(t, g, G, n)$; $u$ is differentiable,
since it is twice continuously differentiable. The map

$$g' \mapsto \big((1 - t)\,n\,l(t, g', G, n) + g',\ l(t, g', G, n),\ G\big)$$

has derivative

$$\big((1 - t)\,n\,\partial l/\partial g + 1,\ \partial l/\partial g,\ 0\big)$$

at $g$, by the [product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)
with the [constant](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md) $(1 - t)\,n$, the [sum rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md)
and the [identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md). By the [chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md)
and the first-order condition of hypothesis 1,

$$\frac{\partial v}{\partial g} = u_c\Big((1 - t)\,n\,\frac{\partial l}{\partial g} + 1\Big) + u_l\,\frac{\partial l}{\partial g} = u_c .$$

In the same way, using the [difference rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md) for $t' \mapsto 1 - t'$,

$$\partial v/\partial t = u_c\big({-n\,l} + (1 - t)\,n\,\partial l/\partial t\big) + u_l\,\partial l/\partial t = -u_c\, z$$

and

$$\partial v/\partial G = u_c (1 - t)\,n\,\partial l/\partial G + u_l\,\partial l/\partial G + u_G = u_G.$$

Hence $\lambda = u_c$, $\partial v/\partial t = -\lambda z$ and $\partial v/\partial G = \lambda m$.

*Conclusion 1.* With $\partial v/\partial g = \lambda$, the first condition reads $N \int (\alpha - \eta)\,dF = 0$; since $N > 0$ and $\int dF = 1$, $\int \alpha\,dF = \eta$, and
the marginal cost of public funds $\eta/\int \alpha\,dF$ is $1$.

*Conclusion 2.* By the definition of the compensated response,

$$\eta\, t\, n\,\partial l/\partial t = \eta\, t\, n\,\partial l^c/\partial t - z\,\eta\, t\, n\,\partial l/\partial g,$$

so the
integrand of the second condition is $-z\,\alpha + \eta z + \eta\, t\, n\,\partial l^c/\partial t$, and

$$t\, n\,\partial l^c/\partial t = \frac{t}{1 - t}\,\varepsilon^c_{lt}\, z.$$

By conclusion 1,
$\int \alpha z\,dF = \mathrm{cov}[\alpha, z] + \eta \int z\,dF$, so the condition becomes

$$-\mathrm{cov}[\alpha, z] + \eta\,\frac{t}{1 - t}\int \varepsilon^c_{lt}\, z\,dF = 0.$$

Dividing by
$\eta \int z\,dF = \int \alpha\,dF \int z\,dF > 0$ gives $\xi_z - \mathrm{MEB}_t = 0$.

*Conclusion 3.* By the definition of the compensated response and $u_G = \lambda m$, the integrand of the third condition is

$$\lambda m + \eta\, t\, n\, m\,\partial l/\partial g + \eta\, t\, n\,\partial l^c/\partial G = \alpha m + \frac{\eta t}{G}\,\varepsilon^c_{lG}\, z.$$

Since $u_G > 0$ and $u_c > 0$, $m > 0$ and
$\int m\,dF > 0$, and by conclusion 1,

$$\int \alpha m\,dF = \mathrm{cov}[\alpha, m] + \eta \int m\,dF = \eta\,(1 - \xi_G) \int m\,dF.$$

The condition becomes

$$N \eta\,(1 - \xi_G) \int m\,dF + \frac{N \eta\, t}{G}\, \bar\varepsilon^c_{lG} \int z\,dF = p\,\eta;$$

dividing by $\eta$ and writing $N t \int z\,dF/G = \gamma_t\, p$ gives conclusion 3.

## Depends on

- [Diamond social marginal value of income and the marginal cost of public funds](../diamond-marginal-cost-of-public-funds/diamond-marginal-cost-of-public-funds.md)

## Proof depends on

- [Chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md)
- [Product rule for derivatives in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)
- [Sum rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md)
- [Difference rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md)
- [Derivative of a constant function](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md)
- [Derivative of the identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md)

## Sources

- Bas Jacobs, "The marginal cost of public funds is one at the optimal tax system", *International Tax and Public Finance* 25(4) (2018), 883–912, <https://doi.org/10.1007/s10797-017-9481-0>, Section 2.1 (the first-order condition (3) for labor supply and the derivatives of indirect utility), Section 3 (the Lagrangian
  (6) and the first-order conditions (7), (8) and (10)) and Section 3.1 (Definitions 3 and 4, equations (13) and (14), the marginal excess
  burden (15), and Proposition 1 with its proof, equations (18)–(21)), with the consumption tax normalized to zero.
  The source obtains the derivatives of indirect utility from Roy's identity; this page derives them from the first-order condition (3),
  stating an interior labor choice and differentiable labor supply as hypotheses. The source's Lemma 1 shows that $\mathrm{MEB}_t$ is the
  marginal excess burden of the income tax; that derivation is not stated here. The source writes conclusion 2 as
  $\mathrm{MCF}_t = (1 - \xi_z)/(1 - \mathrm{MEB}_t) = 1$, which is equivalent when $\mathrm{MEB}_t \neq 1$. The source's assumption that $\lambda$ is
  nonincreasing in $n$, which signs the distributional characteristics, and its assumption that the second-order conditions hold are not
  used.
