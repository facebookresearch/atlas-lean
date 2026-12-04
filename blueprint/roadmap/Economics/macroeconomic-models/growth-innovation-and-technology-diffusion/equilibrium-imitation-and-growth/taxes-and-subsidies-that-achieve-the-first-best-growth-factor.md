# Taxes and subsidies that achieve the first-best growth factor

In the [imitation economy](imitation-economy-with-heterogeneous-firms.md) with [CRRA utility](../../../choice-and-utility/arrow-pratt-measures-of-risk-aversion/crra-utility.md) $u(Y) = Y^{1-\gamma}/(1 - \gamma)$, let $F_0$ be Pareto with
$m_0 > 0$ and shape $\alpha$, and assume $(\alpha - 1)/\alpha < \beta < 1$, $\gamma > 1$ and $\alpha > \gamma/(\gamma - 1)$. Let

$$g = \Bigl(\frac{\beta\alpha}{\alpha - 1}\Bigr)^{1/(\gamma - 1)} > 1$$

be the planner's growth factor of [planner growth factor with a Pareto productivity distribution](planner-growth-factor-with-pareto-productivity.md), and
let $1 + r = g^\gamma/\beta$ be the interest rate the consumer's condition gives at that growth factor. Put

$$\varsigma = \frac{\alpha g\,(1 - g^{-\alpha})}{1 + \alpha(g^\alpha - 1)},\qquad \tau = \varsigma\,(g^{\alpha - 1} - 1).$$

Then $\tau > 0$, $\varsigma > 0$ and

$$\tau + \varsigma = 1 - \frac{1}{1 + \alpha(g^\alpha - 1)} < 1;$$

the budget is balanced, $\tau\int_{gm}^\infty z\,dF(z) = \varsigma\int_m^{gm} z\,dF(z)$ for the Pareto $F$ with minimum $m$; and $(\tau, \varsigma)$ solves the
equation of the [growth factor with production taxes and search subsidies](growth-factor-with-production-taxes-and-search-subsidies.md) at this $g$ and $r$:
taxing producers and subsidizing searchers in this way makes the decentralized growth factor equal to the first best.

*Proof.* From $g^{\gamma - 1} = \beta\alpha/(\alpha - 1)$ and $1/(1 + r) = \beta g^{-\gamma}$ we get $A = \frac{1}{1+r}\frac{\alpha}{\alpha - 1} = 1/g$ and

$$\frac{r}{1 + r} = 1 - \beta g^{-\gamma} = 1 - \frac{\alpha - 1}{\alpha g} ,$$

so $\frac{r}{1 + r} + A = 1 + \frac{1}{\alpha g}$. The growth-factor equation at $g$ becomes,
after multiplying by $g$,

$$g^\alpha\Bigl[(1 - \tau) - \varsigma\Bigl(1 + \frac{1}{\alpha g}\Bigr)\Bigr] = 1 - \tau - \varsigma,\quad\text{that is}\quad (1 - \tau)(g^\alpha - 1) = \varsigma\Bigl(g^\alpha + \frac{g^{\alpha - 1}}{\alpha} - 1\Bigr).$$

With $\tau = \varsigma(g^{\alpha - 1} - 1)$, $1 - \tau = 1 + \varsigma - \varsigma g^{\alpha - 1}$, and the equation reduces to

$$g^\alpha - 1 = \varsigma\,g^{\alpha - 1}\bigl(1/\alpha + g^\alpha - 1\bigr) ,$$

which is the formula for $\varsigma$. Then

$$\tau + \varsigma = \varsigma g^{\alpha - 1} = \alpha(g^\alpha - 1)/(1 + \alpha(g^\alpha - 1)) .$$

Since $\beta\alpha/(\alpha - 1) > 1$ and $\gamma > 1$, $g > 1$; with $\alpha > 1$ this gives
$g^\alpha > 1$ and $g^{\alpha - 1} > 1$, so $\varsigma > 0$, $\tau > 0$ and $\tau + \varsigma \in (0, 1)$; the bracket in the growth-factor equation equals
$(1 - \tau - \varsigma)/g^\alpha > 0$. The hypotheses of the growth-factor page also hold: $r > 0$ because $g > 1 > \beta$, $g < 1 + r = g^\gamma/\beta$ because
$g^{\gamma - 1} = \beta\alpha/(\alpha - 1) > \beta$, $\tau + \varsigma < 1$, and $\alpha > 1$. For the budget, with $dF(z) = \alpha m^\alpha z^{-\alpha - 1}dz$,
$\int_{gm}^\infty z\,dF = \frac{\alpha}{\alpha - 1}m g^{1 - \alpha}$ and $\int_m^{gm} z\,dF = \frac{\alpha}{\alpha - 1}m(1 - g^{1 - \alpha})$, so balance is
$\tau g^{1 - \alpha} = \varsigma(1 - g^{1 - \alpha})$, that is $\tau = \varsigma(g^{\alpha - 1} - 1)$. $\square$

The source states this as Proposition 4, that the constrained planner can use $\tau$ and $\varsigma$ to achieve the first-best solution of the unconstrained
planner, and proves it in its Appendix B by the same substitution; the page states what that proof establishes, the existence of a feasible, balanced
$(\tau, \varsigma)$ under which the tax economy's growth factor equals the planner's. The source's derivation of the tax economy's growth factor (online
Appendix D) is on the linked page; the source's condition $\alpha > \gamma/(\gamma - 1)$ is kept although this argument does not use it.

## Depends on

- [Imitation economy with heterogeneous firms](imitation-economy-with-heterogeneous-firms.md)
- [CRRA (isoelastic) utility](../../../choice-and-utility/arrow-pratt-measures-of-risk-aversion/crra-utility.md)
- [Planner growth factor with a Pareto productivity distribution](planner-growth-factor-with-pareto-productivity.md)
- [Growth factor with production taxes and search subsidies](growth-factor-with-production-taxes-and-search-subsidies.md)

## Proof depends on

None.

## Sources

- J. Perla and C. Tonetti, "Equilibrium imitation and growth", *Journal of Political Economy* 122(1):52–76, 2014, <https://doi.org/10.1086/674362>:
    - Section IV.B, the constrained planner problem (25)–(30) and Proposition 4 (copy pp.20–21);
    - Appendix B, equations (B1)–(B9) (copy pp.23–24).
