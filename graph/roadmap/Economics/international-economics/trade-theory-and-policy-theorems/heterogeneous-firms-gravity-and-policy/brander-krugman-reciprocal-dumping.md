# Brander-Krugman reciprocal dumping

With identical Cournot firms in two segmented national markets and nonprohibitive transport costs, equilibrium has two-way trade in an identical good, and each firm's export earns less per unit shipped than its home sales: reciprocal dumping.

**Setting.** Two countries each have one firm producing the same good at constant marginal cost $c>0$. Markets are segmented: each firm chooses separately its sales in each market, and the markets have the same inverse demand $P(Q)$, twice continuously differentiable with $P'<0$ and $P'(Q)+qP''(Q)<0$ for $0\le q\le Q$. Shipping follows [iceberg trade costs](iceberg-trade-cost-matrix.md) $d_{12}=d_{21}=d>1$, so delivering one unit abroad costs $cd$. Let $q^m$ maximize $(P(q)-c)q$ and assume trade costs are not prohibitive:

$$
P(q^m)>c\,d.
$$

**Theorem (Brander & Krugman 1983).** In each market there is a unique Cournot equilibrium, and in it the local firm sells $q>0$ and the foreign firm sells $x>0$ with $q>x$. The market price $p=P(q+x)$ satisfies $p>cd$, so both goods cross the border in both directions, and each exporter receives $p/d<p$ per unit shipped while receiving $p$ per unit sold at home.

**Proof idea.** The first-order conditions are $P(Q)+qP'(Q)=c$ and $P(Q)+xP'(Q)=cd$; subtracting gives $(q-x)P'(Q)=c-cd<0$, so $q>x$. The curvature condition makes best responses slope down with slope in $(-1,0)$ where they are positive, and they are flat where the output is zero, which gives uniqueness, and the foreign firm's marginal revenue at $x=0$ against $q^m$ is $P(q^m)>cd$, so its sales are positive.

## Depends on

- [Iceberg trade costs between locations](iceberg-trade-cost-matrix.md)

## Proof depends on

None.

## Sources

- [Brander & Krugman (1983), A reciprocal dumping model of international trade (working-paper version of the Journal of International Economics article)](https://doi.org/10.3386/w1194)
