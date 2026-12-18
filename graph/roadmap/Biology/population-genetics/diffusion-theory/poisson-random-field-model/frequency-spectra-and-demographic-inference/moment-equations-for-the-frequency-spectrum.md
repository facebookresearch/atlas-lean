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

Multiply the forward equation for $g$ by $x^n$, integrate over $(0, 1)$, and integrate by parts, once against the drift term and twice against the diffusion term, using the boundary conditions of $g$ (Section 5, (32)–(33)); the boundary value $g(0+, t) = \theta\rho(t)$ gives the influx term $\theta/2$ of the equation for $\mu_0$.

## Remarks

The source states no condition on $\rho$ or $h$; the continuity of $\rho$ and the integrability condition on $h$ are added hypotheses. For $S \ne 0$ the system is not closed (Section 9); for $S = 0$ it is lower triangular and the source solves it explicitly (Section 5), as [the moments of the neutral frequency spectrum under changing population size](neutral-spectrum-moments-under-changing-size.md) states.

In (33) the source drops the boundary term $\bigl[(x^{n+1} - x^{n+2})\, \partial_x g(x, t)\bigr]_0^1$ without comment. The last line of (32) is printed as $(n + 1)\mu_n - (n + 2)\mu_{n+1}(t)$, the opposite sign of the integral on the line above it; (34) and (35) carry the sign of that integral, as stated here.

## Expansion

Derived on this page, not stated in the source:

- The continuity of $\rho$ cannot simply be dropped: for $\rho$ equal to $1$ on $[0, 1)$ and to $2$ afterwards, $S = 0$ and $h = 0$, the right-hand side of the equation for $\mu_0$ jumps at $t = 1$, so $\mu_0$ is not differentiable there.
- The integrability condition on $h$ makes the initial moments $\int_0^1 x^{n+1}(1 - x) h(x)\, dx$ finite.

## Sources

- S. N. Evans, Y. Shvets and M. Slatkin, Non-equilibrium theory of the allele frequency spectrum, *Theor. Popul. Biol.* 71 (2007), 109–119, <https://doi.org/10.1016/j.tpb.2006.06.005>, Section 5, (32)–(35), and Section 9. Section and equation numbers as in arXiv:q-bio/0604010v2, <https://arxiv.org/abs/q-bio/0604010v2>.
