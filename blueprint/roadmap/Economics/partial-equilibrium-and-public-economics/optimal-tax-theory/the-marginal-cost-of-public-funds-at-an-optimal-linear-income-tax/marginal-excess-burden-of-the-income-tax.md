# The marginal excess burden of the income tax

In the [linear-tax economy with a public good](../diamond-marginal-cost-of-public-funds/diamond-marginal-cost-of-public-funds.md), fix a policy $(t, g, G)$ with $t < 1$. For each worker $n$, suppose that
labor $l(n) > 0$ is an interior choice satisfying $u_c\,(1 - t)\,n + u_l = 0$; that the maps $(t', g') \mapsto v(t', g', G, n)$ and $(t', g') \mapsto l(t', g', G, n)$
are (Fréchet) differentiable at $(t, g)$; and that a *compensating transfer* $s_n$ is given: a function of $t'$ near $t$ with $s_n(t) = 0$, differentiable at
$t$, such that $v(t', g + s_n(t'), G, n) = v(t, g, G, n)$ for $t'$ near $t$. Let $R_n(t') = t'\,n\,l\big(t', g + s_n(t'), G, n\big) - s_n(t')$ be the net revenue from $n$
under the compensated reform. Then for every $n$

$$s_n'(t) = z(n), \qquad \frac{d}{dt'}\,l\big(t', g + s_n(t'), G, n\big)\Big|_{t' = t} = \frac{\partial l^c}{\partial t}(n), \qquad R_n'(t) = t\,n\,\frac{\partial l^c}{\partial t}(n),$$

with the compensated response

$$\partial l^c/\partial t = \partial l/\partial t + n\,l\,\partial l/\partial g.$$

Consequently, if $\int z\,dF > 0$ and $\varepsilon^c_{lt}\,z$ is integrable,

$$\mathrm{MEB}_t \equiv -\frac{\int R_n'(t)\,dF(n)}{\int z\,dF} = -\frac{t}{1 - t}\,\bar\varepsilon^c_{lt}.$$

## Proof

As on [the marginal cost of public funds page](marginal-cost-of-public-funds-is-one-at-an-optimal-linear-income-tax.md), the first-order condition gives $\partial v/\partial t = -\lambda z$ and $\partial v/\partial g = \lambda$ with
$\lambda = u_c > 0$. The curve $t' \mapsto (t', g + s_n(t'))$ has derivative $(1, s_n'(t))$ at $t$, by the [identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md),
[constant](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md) and [sum](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md) rules, so by the
[chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md) the constant map $t' \mapsto v(t', g + s_n(t'), G, n)$ has derivative

$$\partial v/\partial t + (\partial v/\partial g)\,s_n'(t) = \lambda\,(s_n'(t) - z) = 0$$

at $t$, so $s_n'(t) = z$. The same chain rule gives the derivative of labor along the curve as

$$\partial l/\partial t + (\partial l/\partial g)\,z = \partial l^c/\partial t.$$

By the [product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md) and the
[difference rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md),

$$R_n'(t) = n\,l + t\,n\,\partial l^c/\partial t - z = t\,n\,\partial l^c/\partial t.$$

Finally

$$t\,n\,\partial l^c/\partial t = \frac{t}{1 - t}\,\varepsilon^c_{lt}\,z,$$

so $\int R_n'(t)\,dF = \frac{t}{1 - t}\,\bar\varepsilon^c_{lt}\int z\,dF$.

## Depends on

- [Diamond social marginal value of income and the marginal cost of public funds](../diamond-marginal-cost-of-public-funds/diamond-marginal-cost-of-public-funds.md)

## Proof depends on

- [The marginal cost of public funds is one at an optimal linear income tax](marginal-cost-of-public-funds-is-one-at-an-optimal-linear-income-tax.md)
- [Chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md)
- [Product rule for derivatives in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)
- [Sum rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md)
- [Difference rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md)
- [Derivative of a constant function](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md)
- [Derivative of the identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md)

## Sources

- Bas Jacobs, "The marginal cost of public funds is one at the optimal tax system", *International Tax and Public Finance* 25(4) (2018), 883–912, <https://doi.org/10.1007/s10797-017-9481-0>, Section 3.1, Lemma 1 (the marginal excess burden of the income tax), equations (15)–(16) and its proof, with the
  consumption tax normalized to zero. The existence and differentiability of the compensating transfers, and the joint differentiability of
  indirect utility and labor supply in the tax rate and the transfer, are stated as hypotheses.
