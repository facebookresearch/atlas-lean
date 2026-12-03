# Optimal tax rates on earnings and contributions

In the [warm-glow contribution economy](../optimal-treatment-of-tax-expenditures/warm-glow-contribution-economy.md), consider a policy $(s, t, R, G_0)$ with $s < 1$ and $1 + t > 0$, and suppose that:

1. each $u^h$ is differentiable, each individual's choice is interior, with $u^h_z = -(1 - s)\,u^h_c$ and $u^h_g = (1 + t)\,u^h_c$, and the partial
   maps of $z^h$ and $g^h$ in $1 - s$, in $1 + t$ and in $R$, at fixed $G$, are differentiable at the policy;
2. the first-order conditions of the government's problem with respect to $s$, $t$ and $R$ hold in the form

    $$-\int \lambda^h\big[v^h_{1-s} + v^h_G\,\bar G_{1-s}\big]d\mu + \kappa\big[\bar Z - s \bar Z_{1-s} - t \bar G_{1-s}\big] = 0, \qquad
    \int \lambda^h\big[v^h_{1+t} + v^h_G\,\bar G_{1+t}\big]d\mu + \kappa\big[\bar G + s \bar Z_{1+t} + t \bar G_{1+t}\big] = 0,$$

    $$\int \lambda^h\big[v^h_R + v^h_G\,\bar G_R\big]d\mu + \kappa\big[-1 + s \bar Z_R + t \bar G_R\big] = 0,$$

    with integrable integrands;

3. the source's Assumptions 1–3 hold: there are no income effects on earnings ($z^h_R = 0$ for every $h$), aggregate earnings do not depend on $G_0$ or
   on $1 + t$ ($\bar Z_{G_0} = 0$ and $\bar Z_{1+t} = 0$), and every compensated contribution supply does not depend on $1 - s$; together with the
   aggregate relations the source derives from them, $\bar Z_R = 0$ and $\bar G_{1-s} = \bar Z\,\hat G_R$; and $e_Z > 0$ and $q > 0$.

Then

$$t = -e + \frac{1 - b(G)}{q}, \qquad \frac{s}{1 - s} = \frac{1}{e_Z}\big[1 - b(Z) - (t + e)\,\hat G_R\big], \qquad b(R) = 1 - (t + e)\,\bar G_R .$$

If moreover $\bar Z_{G_0} = 0$, $1 + \bar G_{G_0} \neq 0$, and the first-order condition with respect to $G_0$ holds,

$$\int \lambda^h\big[v^h_G + v^h_G\,\bar G_{G_0}\big]d\mu + \kappa\big[-1 + s \bar Z_{G_0} + t \bar G_{G_0}\big] = 0,$$

then

$$e = 1 - (t + e)\,\bar G_{G_0} = \frac{1 - t\,\bar G_{G_0}}{1 + \bar G_{G_0}} \qquad\text{and}\qquad t = -1 + \frac{1 + \bar G_{G_0}}{q}\,\big[1 - b(G)\big].$$

## Proof

*Derivatives of indirect utility.* Fix $h$ and $G$; $v^h = u^h(c, z, g, G)$ with $c = (1 - s)\,z + R - (1 + t)\,g$, $z = z^h$ and $g = g^h$. Along each of
$1 - s$, $1 + t$ and $R$ the map to $(c, z, g, G)$ is differentiable, by the [product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md),
the [sum rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md), the [difference rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md), the
[constant](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md) and the [identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md), and the
[chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md) applies. The terms in the responses of $z$ and $g$ carry the factors
$u^h_c (1 - s) + u^h_z$ and $u^h_g - (1 + t)\,u^h_c$, which vanish by hypothesis 1, so $v^h_R = u^h_c$, $v^h_{1-s} = z^h v^h_R$ and $v^h_{1+t} = -g^h v^h_R$.

*Rewritten conditions.* Since $\bar G_{1-s}$, $\bar G_{1+t}$, $\bar G_R$ and $\bar G_{G_0}$ do not depend on $h$, $\int \lambda^h v^h_G\,\bar G_x\,d\mu = \kappa\, e\, \bar G_x$; and
$\int \lambda^h v^h_{1-s}\,d\mu = \kappa\, b(Z)\,\bar Z$, $\int \lambda^h v^h_{1+t}\,d\mu = -\kappa\, b(G)\,\bar G$ and $\int \lambda^h v^h_R\,d\mu = \kappa\, b(R)$. Dividing by $\kappa$, the
conditions for $s$, $t$, $R$ and $G_0$ become

$$[1 - b(Z)]\,\bar Z = s \bar Z_{1-s} + (t + e)\,\bar G_{1-s}, \qquad [1 - b(G)]\,\bar G = -s \bar Z_{1+t} - (t + e)\,\bar G_{1+t},$$

$$1 - b(R) = s \bar Z_R + (t + e)\,\bar G_R, \qquad e = 1 - s \bar Z_{G_0} - (t + e)\,\bar G_{G_0}.$$

*Formulas.* With $\bar Z_{1+t} = 0$ and $\bar G_{1+t} = -q \bar G$, the second condition gives $[1 - b(G)]\,\bar G = (t + e)\,q\,\bar G$, and $\bar G > 0$, $q > 0$ give the
formula for $t$. With $\bar G_{1-s} = \bar Z\,\hat G_R$, dividing the first by $\bar Z > 0$ gives

$$1 - b(Z) - (t + e)\,\hat G_R = s \bar Z_{1-s}/\bar Z = \frac{s}{1 - s}\,e_Z.$$

With
$\bar Z_R = 0$ the third gives the formula for $b(R)$. With $\bar Z_{G_0} = 0$ the fourth gives $e = 1 - (t + e)\,\bar G_{G_0}$, so $e\,(1 + \bar G_{G_0}) = 1 - t\,\bar G_{G_0}$;
substituting $e = -t + [1 - b(G)]/q$ gives

$$t\,(1 + \bar G_{G_0}) - t\,\bar G_{G_0} = -1 + (1 + \bar G_{G_0})\,[1 - b(G)]/q,$$

the last formula.

## Depends on

- [The warm-glow contribution economy](../optimal-treatment-of-tax-expenditures/warm-glow-contribution-economy.md)

## Proof depends on

- [Chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md)
- [Product rule for derivatives in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)
- [Sum rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md)
- [Difference rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md)
- [Derivative of a constant function](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md)
- [Derivative of the identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md)

## Sources

- Emmanuel Saez, "The optimal treatment of tax expenditures", *Journal of Public Economics* 88(12) (2004), 2657–2684, <https://doi.org/10.1016/j.jpubeco.2003.09.004>, Section 2.1 (the Roy identities), Section 2.4 (the first-order conditions (2)–(5) and their rewritten form (7)–(10)) and
  Section 3.1 (Assumptions 1–3, equations (11)–(12), and Proposition 1, equations (13)–(17), with its proof). This page states Assumptions 1–3 as hypotheses, with the aggregate relations the source derives from them, including (12), $\bar G_{1-s} = \bar Z\,\hat G_R$. The source obtains the Roy identities directly; this
  page derives them from the individual's first-order conditions, stated with an interior choice as a hypothesis.
