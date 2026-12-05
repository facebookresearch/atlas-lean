# Moment equations for the Wright–Fisher frequency spectrum under changing population size

Let $\theta > 0$, $S \in \mathbb{R}$ and $\rho$ a continuous positive function on $[0, \infty)$, and let $f$ be the [frequency spectrum](forward-equation-for-the-frequency-spectrum.md) of the Wright–Fisher diffusion with genic selection $S$ and relative population size $\rho(t)$, with drift $Sx(1 - x)$ and infinitesimal variance $x(1 - x)/\rho(t)$, started from derived alleles whose intensity $h(y)\,dy$ satisfies $\int_0^1 x(1 - x) h(x)\, dx < \infty$. Put $g(x, t) = x(1 - x) f(x, t)$ and

$$\mu_n(t) = \int_0^1 x^n g(x, t)\, dx, \qquad n = 0, 1, 2, \ldots.$$

Then for $t > 0$

$$\mu_0'(t) = \frac{\theta}{2} - \frac{1}{\rho(t)}\, \mu_0(t) + S\bigl(\mu_0(t) - 2\mu_1(t)\bigr)$$

and, for every $n \ge 1$,

$$\mu_n'(t) = \frac{1}{2\rho(t)}\Bigl[(n + 1)n\, \mu_{n-1}(t) - (n + 2)(n + 1)\, \mu_n(t)\Bigr] + S\bigl((n + 1)\mu_n(t) - (n + 2)\mu_{n+1}(t)\bigr).$$

## Depends on

- [Forward equation and influx boundary condition for the allele frequency spectrum](forward-equation-for-the-frequency-spectrum.md)

## Proof depends on

- [Forward equation and influx boundary condition for the allele frequency spectrum](forward-equation-for-the-frequency-spectrum.md)

## Proof sketch

Multiply the forward equation for $g$ by $x^n$ and integrate over $(0, 1)$ (Section 5, (32)–(33)). One integration by parts against the drift term gives $\int_0^1 x^n x(1 - x)\, \partial_x g\, dx = -(n + 1)\mu_n + (n + 2)\mu_{n+1}$, the boundary term vanishing because $g$ has a finite limit at $0$ and tends to $0$ at $1$. Two integrations by parts against the diffusion term give $\int_0^1 x^n x(1 - x)\, \partial_x^2 g\, dx = \mathbf{1}\{n = 0\}\,\theta\rho(t) + \mathbf{1}\{n \ne 0\}(n + 1)n\,\mu_{n-1} - (n + 2)(n + 1)\mu_n$; the boundary condition $g(0+, t) = \theta\rho(t)$ produces the influx term $\theta/2$ of the equation for $\mu_0$.

## Remarks

The source states no condition on $\rho$ or $h$; continuity of $\rho$ makes the equations hold at every $t > 0$ (for $\rho$ equal to $1$ on $[0, 1)$ and to $2$ afterwards, $S = 0$ and $h = 0$, the right-hand side of the equation for $\mu_0$ jumps at $t = 1$), and the condition on $h$ makes the moments finite. For $S \ne 0$ the system is not closed, since the equation for $\mu_n$ involves $\mu_{n+1}$ (Section 9); for $S = 0$ it is lower triangular and is solved explicitly in [the moments of the neutral frequency spectrum under changing population size](neutral-spectrum-moments-under-changing-size.md).

In (33) the source drops the boundary term $\bigl[(x^{n+1} - x^{n+2})\, \partial_x g(x, t)\bigr]_0^1$ without comment. The last line of (32) is printed as $(n + 1)\mu_n - (n + 2)\mu_{n+1}(t)$, the opposite sign of the integral on the line above it; (34) and (35) carry the sign of that integral, as stated here.

## Sources

- S. N. Evans, Y. Shvets and M. Slatkin, Non-equilibrium theory of the allele frequency spectrum, *Theor. Popul. Biol.* 71 (2007), 109–119, <https://doi.org/10.1016/j.tpb.2006.06.005>, Section 5, (32)–(35), and Section 9. Section and equation numbers as in arXiv:q-bio/0604010v2, <https://arxiv.org/abs/q-bio/0604010v2>.
