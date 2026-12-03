# Earnings choice with isoelastic quasilinear utility

Fix an elasticity $e > 0$. An agent of ability $n > 0$ chooses earnings $z \ge 0$ and consumption $c$ to maximize
$u_n(c, z) = c - \frac{n}{1 + 1/e}\big(\frac{z}{n}\big)^{1 + 1/e}$ subject to a budget $c = C(z)$. Abilities are distributed with distribution function $F$
on $(0, \infty)$.

- Under a *linear tax* at rate $t < 1$, $C(z) = (1 - t)z + r$.
- Under a *convex kink* at $z^* > 0$ with rates $t_0 < t_1 < 1$, $C(z) = (1 - t_0)z + r$ for $z \le z^*$ and $C(z) = (1 - t_0)z^* + (1 - t_1)(z - z^*) + r$ for
  $z \ge z^*$.

Write $\rho = \big(\frac{1 - t_0}{1 - t_1}\big)^e > 1$, $H_0(z) = F\big(z/(1 - t_0)^e\big)$ for the distribution of earnings under the linear tax $t_0$, and, when $F$ has a density
$f$, $h_0(z) = f\big(z/(1 - t_0)^e\big)/(1 - t_0)^e$.

## Depends on

None: the definitions use only real functions.

## Proof depends on

None: a definition has no proof.

## Sources

- Emmanuel Saez, "Do Taxpayers Bunch at Kink Points?", *American Economic Journal: Economic Policy* 2(3) (2010), 180–212, <https://doi.org/10.1257/pol.2.3.180>, Section I.B (the quasilinear isoelastic utility, the linear budget and the kinked budget with rates $t_0 < t_1$ above
  $z^*$, and the earnings distribution $H_0$ under $t_0$).
  Version read: the published article (header "American Economic Journal: Economic Policy 2 (August 2010): 180–212", with the DOI); the bank also holds a 2009 accepted manuscript of the same work, not used here.
