# The cost-effective carbon price follows the Hotelling rule

Work in the [model without the warming delay](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md) with damages ignored ($\gamma = 0$), under the constraint $S \le \bar S$, with the balanced-growth hypothesis (BG), $a = \rho - n + (\eta - 1)\tilde g$, and aggregate output $Q$ and carbon price $p = Q(\phi - \varphi E)$ as on [the optimal carbon price](the-optimal-carbon-price-grows-faster-than-output-and-converges-to-its-growth-rate.md). As in [the constrained problem](under-a-binding-cumulative-emissions-constraint-the-carbon-price-adds-a-hotelling-premium.md), the first-order conditions on $[0, \bar t)$, where the constraint's multiplier vanishes, are $\lambda_S = \hat c^{-\eta}\hat q(\phi - \varphi E)$ and, now with $\gamma = 0$, $\dot\lambda_S = r\lambda_S$.

**Theorem.** Suppose $E$ is differentiable on $\mathbb{R}$, and these conditions and (BG) hold on $[0, \bar t)$. Then for $t \in [0, \bar t]$:

1. $\phi - \varphi E(t) = (\phi - \varphi E(0))\, e^{at}$, equivalently

    $$
    E(t) = \frac{\phi}{\varphi} - \big(\frac{\phi}{\varphi} - E(0)\big)e^{at};
    $$

2. $p(t) = Q(0)\,(\phi - \varphi E(0))\, e^{(\rho + \eta\tilde g)t}$.

**Proof.** *Part 1.* With $\gamma = 0$, the computation of part 2 on the model page gives $-\varphi\dot E = a(\phi - \varphi E)$ on $(0, \bar t)$. So $m = \phi - \varphi E$ satisfies $\dot m = am$, and $m(t)e^{-at}$ has zero derivative on $(0, \bar t)$. By the [mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md) on each $[s, t] \subset [0, \bar t]$, it is constant, which gives part 1.

*Part 2.* By part 1 of the carbon-price page, $Q(t) = Q(0)e^{(\tilde g + n)t}$. Also $a + \tilde g + n = \rho + \eta\tilde g$.

So the cost-effective price share grows at the rate $a$, and the price in levels grows at a constant rate. This is the simple Hotelling rule, with no adjustment for decay of atmospheric CO₂: in this model warming is linear in cumulative emissions, which do not decay. Part 1 is the source's equation (49), in which $c/a = \phi/\varphi$, and part 2 is its Proposition 4 (equation (34)). The source's (34) prints the growth factor as $e^{(\rho - n + \eta\tilde g)t}$; part 2 here has $e^{(\rho + \eta\tilde g)t}$, which is what follows when aggregate output grows at $\tilde g + n$, as in the source's Proposition 2. Measured against output per capita, which grows at $\tilde g$, the rate is $\rho - n + \eta\tilde g$.

## Depends on

- [Peak warming when warming responds instantly to cumulative emissions](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md)
- [The optimal carbon price grows faster than output and converges to its growth rate](the-optimal-carbon-price-grows-faster-than-output-and-converges-to-its-growth-rate.md)
- [Under a binding cumulative-emissions constraint the carbon price adds a Hotelling premium](under-a-binding-cumulative-emissions-constraint-the-carbon-price-adds-a-hotelling-premium.md)

## Proof depends on

- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Section 4.2, Proposition 4 (equation (34)), printed p. 122; Appendix E (equations (48)–(49)), printed p. 128.
