# The small jurisdiction with costly capital adjustment

A small jurisdiction in continuous time has identical, infinitely lived, immobile households, a representative agent who
supplies one unit of local labor inelastically, borrows and lends at the fixed world interest rate $r > 0$, owns a share
$\theta \in [0, 1]$ of local firms and has other endowments of present value $\bar E$. With wage $w_t$, local profits $\pi_t$ and a
present value $T$ of lump-sum taxes, the household's lifetime budget is

$$\int_0^\infty x_t e^{-rt}\,dt = \bar E - T + \int_0^\infty w_t e^{-rt}\,dt + \theta\int_0^\infty \pi_t e^{-rt}\,dt \equiv Y,$$

and
welfare is increasing in $Y$.

Competitive firms produce with the local capital stock $k_t$ and the fixed labor, output $f(k_t)$ with $f' > 0 > f''$, so
$w_t = f(k_t) - k_t f'(k_t)$. Gross investment at rate $i_t$ (per unit of capital) costs $c(i_t)k_t$ in adjustment, with $c' > 0$ and
$c'' > 0$, capital depreciates at rate $\delta$, so $\dot k = (i_t - \delta)k_t$ from a given $k_0$, and the jurisdiction taxes capital at a
time-invariant rate $\tau$ per unit. Firms choose investment to maximize $\int_0^\infty \pi_t e^{-rt}\,dt$, where
$\pi_t = f(k_t) - c(i_t)k_t - \tau k_t - i_t k_t - w_t$. Given an exogenous path of local public spending, the government budget

$$\int_0^\infty G_t e^{-rt}\,dt = T + \int_0^\infty \tau k_t e^{-rt}\,dt$$

determines $T$ from $\tau$, and the government chooses $\tau$ to maximize $Y$.

At a steady state with capital $k_\infty > 0$, let $\epsilon_\infty = f'(k_\infty)/(k_\infty f''(k_\infty)) < 0$ be the elasticity of demand for capital,
and let

$$\rho_1, \rho_2 = \frac{r}{2} \pm \frac{\sqrt{r^2 - 4 k_\infty f''(k_\infty)/c''(\delta)}}{2},$$

so $\rho_1 > r$ and $\rho_2 < 0$.

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- David E. Wildasin, "Fiscal competition in space and time", *Journal of Public Economics* 87(11) (2003), 2571–2588, <https://doi.org/10.1016/S0047-2727(02)00055-5>, Section 2.1 (households, budget (1), firms (2)–(3) and problem (P), government (4)) and Section 2.2, equation (5) and the
  definition of $\epsilon_\infty$. The government budget is the source's equation (4); $k_\infty > 0$ is added so that $\epsilon_\infty$ is defined.
