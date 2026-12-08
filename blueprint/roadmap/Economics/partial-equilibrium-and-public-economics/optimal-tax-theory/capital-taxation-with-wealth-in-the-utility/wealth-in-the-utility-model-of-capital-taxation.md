# The wealth-in-the-utility model of capital taxation

Time is continuous. Individual $i$ has instantaneous utility $u_i(c, k, z) = c + a_i(k) - h_i(z)$, linear in consumption $c$, increasing in
wealth $k$ with $a_i$ increasing and concave, and with an increasing and convex cost $h_i(z)$ of earning labor income $z$, and discounts at rate
$\delta_i > 0$. The lifetime utility of an allocation $\{c_i(t), k_i(t), z_i(t)\}_{t \ge 0}$ is

$$V_i = \delta_i \int_0^\infty \big[c_i(t) + a_i(k_i(t)) - h_i(z_i(t))\big] e^{-\delta_i t}\,dt,$$

for allocations at which this integral is defined. The net
return on capital is $r$ and initial wealth is $k_i^{\text{init}}$. Under a time-invariant tax schedule $T(z, rk)$ on labor and capital incomes,
taken to be differentiable, wealth evolves as $dk_i(t)/dt = r k_i(t) + z_i(t) - T(z_i(t), r k_i(t)) - c_i(t)$. The marginal tax rates are
$T_L' = \partial T/\partial z$ and $T_K' = \partial T/\partial(rk)$, and the net-of-tax return at incomes $(z, rk)$ is $\bar r = r(1 - T_K'(z, rk))$; the
model requires $\delta_i > r(1 - T_K'(z_i(t), r k_i(t)))$ for every individual at every point of the allocations considered. The preferences $a_i$, $h_i$ and $\delta_i$ may differ arbitrarily across individuals.

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Emmanuel Saez and Stefanie Stantcheva, "A simpler theory of optimal capital taxation", *Journal of Public Economics* 162 (2018), 120–142, <https://doi.org/10.1016/j.jpubeco.2017.10.004>, Section 2.1: the utility and the lifetime utility (1), the budget constraint (2), the marginal tax notation, and the requirement
  $\delta_i > \bar r$ in Section 2.1.1, which the source states without naming where $\bar r$ is evaluated; this page requires it at
  every point of the allocation, which includes the source's steady state. The source normalizes lifetime utility by $\delta_i$; the interpretation it gives of that normalization is not
  stated here.
