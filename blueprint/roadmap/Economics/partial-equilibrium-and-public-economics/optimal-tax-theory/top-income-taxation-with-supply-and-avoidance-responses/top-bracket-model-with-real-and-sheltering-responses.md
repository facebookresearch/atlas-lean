# The top-bracket model with real and sheltering responses

*Setup.* Individuals $i$ with density $d\nu(i)$ face a nonlinear tax $T$ on taxable earnings $z$ with a constant marginal rate $\tau$ above a
threshold $\bar z > 0$; the taxpayers in this top bracket have measure one at the optimum. The government maximizes
$W = \int G(u_i)\,d\nu(i)$ subject to $\int T(z_i)\,d\nu(i) \ge T_0$, with $G$ increasing and concave and $T_0 \ge 0$; with $p > 0$ a given number, which the
source reads as the multiplier of this constraint, the social marginal welfare weight of individual $i$ is $g_i = G'(u_i)\,u_{ci}/p$.

*Real responses.* Utility is $u_i(c, z) = c - h_i(z)$ with disposable income $c = z - T(z)$ and $h_i$ increasing and convex. The average earnings
of top-bracket taxpayers are a function $z(1 - \tau)$ of the net-of-tax rate, taken to be differentiable with $z(1 - \tau) > \bar z$. In this model the *labor
supply elasticity* is $e_1 = \frac{1 - \tau}{z} \frac{dz}{d(1 - \tau)}$ and the *Pareto parameter* is $a = z/(z - \bar z)$.

*Sheltering responses.* Real income $y$ splits into ordinary taxable income $z = y - x$, taxed at $\tau$ in the top bracket, and sheltered income
$x$, taxed at a constant rate $t < \tau$. Utility is $u_i(c, y, x) = c - h_i(y) - d_i(x)$ with $c = (1 - \tau)y + (\tau - t)x + r$, where
$r = \tau \bar z - T(\bar z)$ is virtual income, and $h_i$ and $d_i$ are increasing and convex with $h_i'(0) = d_i'(0) = 0$. Aggregate top-bracket real
income and sheltered income are differentiable functions $y(1 - \tau) > 0$ and $x(\tau - t)$, and taxable income is
$z(1 - \tau, t) = y(1 - \tau) - x(\tau - t) > 0$, with $\partial z/\partial(1 - \tau) > 0$. In the sheltering model the *real elasticity* $e_1$ is defined from $y$ instead, $e_1 = \frac{1 - \tau}{y} \frac{dy}{d(1 - \tau)}$,
the *elasticity of taxable income* is $e = \frac{1 - \tau}{z} \frac{\partial z}{\partial(1 - \tau)}$ at constant $t$, the *avoidance share* is
$s = \frac{dx/d(\tau - t)}{\partial z/\partial(1 - \tau)}$, and the *tax-avoidance elasticity* is $e_2 = s\,e$.

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Thomas Piketty, Emmanuel Saez and Stefanie Stantcheva, "Optimal Taxation of Top Labor Incomes: A Tale of Three Elasticities", *American Economic Journal: Economic Policy* 6(1) (2014), 230–271, <https://doi.org/10.1257/pol.6.1.230>, Section I.A: the top-bracket setup, the government problem and the welfare weights; the supply-side model with the elasticity (1)
  and the Pareto parameter after (2); and the tax-avoidance extension with $e_1$, $e$, $s$ (the second expression in (3)) and $e_2 = s \cdot e$.
  The source derives that choices depend only on the net-of-tax rates from the first-order conditions $h_i' = 1 - \tau$ and $d_i' = \tau - t$; this
  page instead takes the aggregate functions as given, and adds the positivity conditions under which the ratios are defined (the source
  states $e > 0$).
