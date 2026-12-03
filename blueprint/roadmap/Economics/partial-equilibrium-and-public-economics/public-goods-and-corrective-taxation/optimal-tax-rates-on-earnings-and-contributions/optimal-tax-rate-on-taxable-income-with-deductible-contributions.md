# The optimal tax rate on taxable income with deductible contributions

In the [warm-glow contribution economy](../optimal-treatment-of-tax-expenditures/warm-glow-contribution-economy.md), suppose contributions are fully deductible, $t = -s$, so that individual $h$ pays tax on taxable
income $y^h = z^h - g^h$. Consider a policy $(s, R, G_0)$ with $s < 1$ satisfying hypotheses 1 and 3 of [optimal tax rates on earnings and contributions](optimal-tax-rates-on-earnings-and-contributions.md)
at $(s, t, R, G_0) = (s, -s, R, G_0)$, and suppose the first-order condition with respect to $s$ along $t = -s$ holds in the form $F_s - F_t = 0$, where
$F_s$ and $F_t$ are the left sides of the conditions for $s$ and $t$ on that page. Let $\bar Y = \bar Z - \bar G > 0$, $b(Y) = \int b^h y^h\,d\mu/\bar Y$, and let

$$e_Y = (1 - s)\big(\bar Z_{1-s} - \bar G_{1-s} - \bar G_{1+t}\big)/\bar Y$$

be the elasticity of aggregate taxable income with respect to $1 - s$ when both prices move ($\bar Z_{1+t} = 0$),
assumed nonzero. Then

$$\frac{s}{1 - s} = \frac{1}{e_Y}\Big[1 - b(Y) + e\Big(q\,\frac{\bar G}{\bar Y} - \hat G_R\,\frac{\bar Z}{\bar Y}\Big)\Big], \qquad e_Y = e_Z\,\frac{\bar Z}{\bar Y} + q\,\bar G\,\frac{1 - s}{\bar Y} - \hat G_R\,\bar Z\,\frac{1 - s}{\bar Y}.$$

If moreover $\bar Z_{G_0} = 0$, $1 + \bar G_{G_0} \neq 0$ and the first-order condition with respect to $G_0$ of that page holds, then $e = (1 + s\,\bar G_{G_0})/(1 + \bar G_{G_0})$.

## Proof

By the main page's proof (derivatives of indirect utility and the rewritten conditions), dividing by $\kappa$,
$F_s/\kappa = [1 - b(Z)]\bar Z - s\bar Z_{1-s} - (t + e)\bar G_{1-s}$ and $F_t/\kappa = [1 - b(G)]\bar G + s\bar Z_{1+t} + (t + e)\bar G_{1+t}$. With $t = -s$, $F_s - F_t = 0$ reads

$$[1 - b(Z)]\bar Z - [1 - b(G)]\bar G = s\bar Z_{1-s} + (e - s)\bar G_{1-s} + s\bar Z_{1+t} + (e - s)\bar G_{1+t}.$$

The left side is $\bar Y - \int b^h (z^h - g^h)\,d\mu = \bar Y\,(1 - b(Y))$. On the right, use $\bar Z_{1+t} = 0$, $\bar G_{1-s} = \bar Z\,\hat G_R$ and $\bar G_{1+t} = -q\bar G$:
it equals

$$s\big(\bar Z_{1-s} - \bar Z\hat G_R + q\bar G\big) + e\big(\bar Z\hat G_R - q\bar G\big) = \frac{s}{1 - s}\,e_Y\,\bar Y - e\big(q\bar G - \hat G_R\bar Z\big),$$

by the definition of $e_Y$. Dividing by $\bar Y\,e_Y$
gives the formula for $s$; the expression for $e_Y$ follows from $e_Z = (1 - s)\bar Z_{1-s}/\bar Z$. The condition for $G_0$ of the main page reads $e = 1 - s\bar Z_{G_0} - (t + e)\bar G_{G_0}$;
with $\bar Z_{G_0} = 0$ and $t = -s$, $e\,(1 + \bar G_{G_0}) = 1 + s\,\bar G_{G_0}$.

## Depends on

- [The warm-glow contribution economy](../optimal-treatment-of-tax-expenditures/warm-glow-contribution-economy.md)
- [Optimal tax rates on earnings and contributions](optimal-tax-rates-on-earnings-and-contributions.md)

## Proof depends on

- [Optimal tax rates on earnings and contributions](optimal-tax-rates-on-earnings-and-contributions.md)

## Sources

- Emmanuel Saez, "The optimal treatment of tax expenditures", *Journal of Public Economics* 88(12) (2004), 2657–2684, <https://doi.org/10.1016/j.jpubeco.2003.11.002>, Section 3.2.1, the first-order condition (19), Proposition 2 (equations (20)–(21)) and its proof. The page derives (19) from
  the conditions for $s$ and $t$ along $t = -s$, and defines $e_Y$ along that path.
