# Stationary density under degradation noise

In a population of cells, the slow effector of an operon is produced at a regulated rate, but its degradation fluctuates because the molecules are few. This page asks what the stationary density of the effector level across cells is.

**Model.** In a population of cells, let $x \ge 0$ be the (dimensionless) level of the slow effector of an operon, degraded at rate $\gamma$ and produced with a regulated rate $\gamma\kappa_d f(x)$, where $\kappa_d$ is a dimensionless constant and, for an inducible operon, $f(x) = \dfrac{1 + x^n}{K + x^n}$ with $K > 1$ and Hill coefficient $n$ (a repressible operon uses a decreasing $f$). With degradation noise of intensity $\sigma > 0$, the level obeys $dx = \gamma\big[\kappa_d f(x) - x\big]dt + \sigma\sqrt{x}\,dw$ (Itô), where $w$ is a standard Brownian motion. Its density $u(t,x)$ across cells obeys the Fokker–Planck equation $\partial_t u = -\partial_x\big[(\gamma\kappa_d f - \gamma x)u\big] + \frac{\sigma^2}{2}\partial_x^2(xu)$ with a reflecting boundary at $0$. Below, $\int^x$ denotes an indefinite integral, whose constant is absorbed into the normalizing constant.

**Theorem.** With degradation noise, the unique, asymptotically stable stationary density is

$$u_*(x) = \frac{\mathcal{C}}{x}\,e^{-2\gamma x/\sigma^2}\exp\Big[\kappa_e\int^x \frac{f(y)}{y}\,dy\Big], \qquad \kappa_e = \frac{2\gamma\kappa_d}{\sigma^2},$$

with $\mathcal{C}$ a normalizing constant.

## Proof sketch

For the diffusion, zero probability flux at the reflecting boundary gives the stationary density directly.

## Sources

- Michael C. Mackey, Marta Tyran-Kamińska and Romain Yvinec, "Molecular distributions in gene regulatory dynamics", *Journal of Theoretical Biology* 274 (2011), 84–96, <https://doi.org/10.1016/j.jtbi.2011.01.020>. Preprint version: arXiv:1009.5810 (2010), Section 5 (degradation noise: Theorem 4), <https://doi.org/10.48550/arXiv.1009.5810>.
