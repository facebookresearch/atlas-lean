
# Task-based economy with dissipation shocks

A unit continuum of households has skill types $z$ in a finite set, with population shares $\ell_z > 0$. A household of type $z$ supplies one unit of labor at wage $w_z$, earns the return $r$ on its assets $a$, and chooses consumption $c$ to maximize $\int_0^\infty e^{-\rho t} c_t^{1-\sigma}/(1 - \sigma)\, dt$, with $\sigma > 0$ and $\sigma \ne 1$ (logarithmic utility when $\sigma = 1$). It is subject to

$$\dot a_t = w_z + r a_t - c_t, \qquad a_t \ge -w_z/r, \qquad a_0 = 0.$$

At rate $p > 0$ a household receives a *dissipation shock*: it consumes all its wealth and restarts from $a = 0$. Here $t$ is the time since the last shock, and the discount rate $\rho > 0$ includes $p$. Its *effective wealth* is $x = a + w_z/r$.

Output is

$$Y = A K^\alpha \prod_z (\psi_z \ell_z)^{(1 - \alpha_z) \eta_z},$$

with $\eta_z > 0$, $\sum_z \eta_z = 1$, automation levels $\alpha_z \in [0, 1)$ and capital share $\alpha = \sum_z \alpha_z \eta_z \in (0, 1)$. Capital depreciates at rate $\delta \ge 0$. A *steady state* consists of $r > 0$, $K > 0$ and wages such that:

- factor prices equal marginal products: $w_z = (1 - \alpha_z)\, \eta_z Y/\ell_z$ and $r + \delta = \alpha Y/K$;
- households follow optimal policies;
- capital markets clear: $K = \sum_z \ell_z \int_0^\infty a_{z,t}\, p e^{-p t}\, dt$, where $p e^{-pt}$ is the density of the time since the last shock.

The wage bill is $\bar w = \sum_z w_z \ell_z$, and the *net capital share* is $\alpha_{\text{net}} = r K/(r K + \bar w)$.

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of real functions and an optimization problem; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- B. Moll, L. Rachel and P. Restrepo, "Uneven growth: automation's impact on income and wealth inequality", *Econometrica* 90(6):2645–2683, 2022, <https://doi.org/10.3982/ECTA19417> (version read: the published article in UCL Discovery, <https://discovery.ucl.ac.uk/id/eprint/10160452/>): Section 2.1, the household problem (1), dissipation shocks, the aggregate production function (2) and Definition 1. The source derives (2) from a task-based model under its Assumption 1; this page takes (2) as the production function.
