# Stationary density under bursting noise

In a population of cells, the slow effector of an operon is produced in random bursts whose frequency depends on its own level. This page asks what the stationary density of the effector level across cells is, and whether the density of every population approaches it.

**Model.** In a population of cells, let $x \ge 0$ be the (dimensionless) level of the slow effector of an operon, degraded at rate $\gamma$. Production occurs in bursts at rate $\gamma\kappa_b f(x)$, where $\kappa_b$ is a dimensionless constant and, for an inducible operon, $f(x) = \dfrac{1 + x^n}{K + x^n}$ with $K > 1$ and Hill coefficient $n$ (a repressible operon uses a decreasing $f$). Burst amplitudes are exponentially distributed with density $h(y) = b^{-1}e^{-y/b}$ (mean burst size $b$). The density $u(t,x)$ of $x$ across cells at time $t$ obeys

$$\partial_t u - \gamma\,\partial_x(xu) = -\gamma\kappa_b f(x)u + \gamma\kappa_b\int_0^x f(y)u(t,y)h(x-y)\,dy.$$

Below, $\int^x$ denotes an indefinite integral, whose constant is absorbed into the normalizing constant.

**Theorem.** With bursting, the equation has the unique stationary density

$$u_*(x) = \frac{\mathcal{C}}{x}\,e^{-x/b}\exp\Big[\kappa_b\int^x \frac{f(y)}{y}\,dy\Big],$$

with $\mathcal{C}$ a normalizing constant (so that $\int_0^\infty u_*(x)\,dx = 1$), and every solution converges to it in $L^1$ (asymptotic stability), that is $\lim_{t\to\infty}\int_0^\infty |u(t,x) - u_*(x)|\,dx = 0$ for every initial density $u(0,x)$.

## Proof sketch

Writing $y = xu_*$, the stationary bursting equation becomes, after a Laplace transform in $x$, the first-order ODE $y' + y/b - \kappa_b f(x)y/x = 0$, solved by quadrature; uniqueness and convergence follow from the theory of stochastic semigroups for this piecewise-deterministic Markov process.

## Sources

- Michael C. Mackey, Marta Tyran-Kamińska and Romain Yvinec, "Molecular distributions in gene regulatory dynamics", *Journal of Theoretical Biology* 274 (2011), 84–96, <https://doi.org/10.1016/j.jtbi.2011.01.020>. Preprint version: arXiv:1009.5810 (2010), Section 4, Theorem 3 (quoted from Mackey and Tyran-Kamińska 2008, Theorem 7), <https://doi.org/10.48550/arXiv.1009.5810>.
