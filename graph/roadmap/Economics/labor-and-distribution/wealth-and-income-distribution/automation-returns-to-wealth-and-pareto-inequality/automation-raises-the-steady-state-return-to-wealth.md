
# Automation raises the steady-state return to wealth

In the [task-based economy with dissipation shocks](task-based-economy-with-dissipation-shocks.md), suppose $(1 - \sigma)(\rho + p\sigma) \le \rho$, which holds whenever $\sigma \ge 1$, so that $g = (r - \rho)/\sigma < r$ for every $r < \rho + p\sigma$. Then there is exactly one steady state with $\rho < r < \rho + p\sigma$. Its return $r^*$ is the unique solution of

$$\frac{1 - \rho/r}{p\sigma + \rho - r} = \frac{\alpha}{1 - \alpha}\, \frac{1}{r + \delta}.$$

Moreover:

1. $r^*$ and the net capital share $\alpha^*_{\text{net}} = (r^* - \rho)/(p\sigma)$ strictly increase with the capital share $\alpha$;
2. an increase in $\alpha_z$ strictly lowers $w_z/w_v$ for every $v \ne z$.

## Depends on

- [The long-run supply of capital](the-long-run-supply-of-capital.md)

## Proof depends on

- [The long-run supply of capital](the-long-run-supply-of-capital.md): the supply curve $k^s$ and the net capital share.
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): for the crossing of supply and demand.
- [Linear saving in effective wealth](linear-saving-in-effective-wealth.md): households' optimal policies are the linear rule $c = (r - g)\, x$ with $g = (r - \rho)/\sigma$, a planned statement of this card used as a proof prerequisite.

*Demand.* The factor prices give $\bar w = \sum_z (1 - \alpha_z) \eta_z Y = (1 - \alpha) Y$ and $K = \alpha Y/(r + \delta)$. So capital relative to the wage bill is $k^d(r) = \alpha/((1 - \alpha)(r + \delta))$, which is positive, continuous and strictly decreasing.

*Crossing.* $k^s - k^d$ is continuous and strictly increasing on $(\rho, \rho + p\sigma)$. It is negative near $\rho$, where $k^s \to 0 < k^d(\rho)$, and positive near $\rho + p\sigma$, where $k^s \to \infty$. So it has exactly one zero $r^*$. Capital market clearing at $r^*$ is $K = k^s(r^*)\, \bar w$, so this is the unique linear-rule steady state in the interval.

*Item 1.* $k^d$ increases strictly in $\alpha$ at every $r$, which moves the zero of $k^s - k^d$ to the right. The net capital share is $(r^* - \rho)/(p\sigma)$ by the supply page.

*Item 2.*

$$w_z/w_v = (1 - \alpha_z)\, \eta_z \ell_v/((1 - \alpha_v)\, \eta_v \ell_z),$$

which decreases strictly in $\alpha_z$.

## Sources
- B. Moll, L. Rachel and P. Restrepo, "Uneven growth: automation's impact on income and wealth inequality", *Econometrica* 90(6):2645–2683, 2022, <https://doi.org/10.3982/ECTA19417> (version read: the published article in UCL Discovery, <https://discovery.ucl.ac.uk/id/eprint/10160452/>): Section 2.2, Proposition 1 with (4) and (5), and the first part of Proposition 2. The source also states that the capital–output ratio increases with $\alpha$ and that output increases in each $\alpha_z$. These statements use its task-based foundations and are planned statements of this card.
