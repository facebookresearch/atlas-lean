# Forward equation and influx boundary condition for the allele frequency spectrum

Let $\theta > 0$, let $\rho$ be a continuous positive function on $[0, \infty)$ (the relative population size), and let $a$ and $b$ be continuous functions on $[0, 1] \times [0, \infty)$, with $a(\cdot, t)$ continuously differentiable and $b(\cdot, t)$ twice continuously differentiable on $(0, 1)$ for each $t$. They are the drift and the infinitesimal variance of a diffusion on $[0, 1]$, a process solving the [time-inhomogeneous martingale problem](../../fixation-and-absorption-in-the-wright-fisher-dif/time-inhomogeneous-martingale-problem.md) for the generators $\mathcal{G}_t = a(\cdot, t)\,\frac{d}{dx} + \frac12 b(\cdot, t)\,\frac{d^2}{dx^2}$ on $C^2[0, 1]$, which is the limit of the chain of allele counts of a population of $2N\rho(t)$ gene copies when counts are divided by $2N\rho(t)$ and time is measured in units of $2N$ generations, as for the Wright–Fisher chain, with selection or without it. Suppose that for each $t$ the diffusion with the coefficients $a(\cdot, t)$ and $b(\cdot, t)$ has a [scale function](../../selection-duality-and-general-one-dimensional-di/scale-function.md) $s$, a strictly increasing solution of $a\,s' + \frac12 b\,s'' = 0$, with $s(0) = 0$ and $s'(0) > 0$.

Consider infinitely many independent loci, each with an ancestral and a derived allele. The derived alleles present at time $0$ have frequencies forming a point process on $(0, 1)$ with intensity $h(y)\,dy$. New mutations arise in the population at total rate $\frac{\theta}{2} \cdot 2N\rho(t)$ per unit time, each at a locus without the derived allele and at frequency $1/(2N\rho(t))$, and the frequency at every locus then evolves as an independent copy of the diffusion. The frequency spectrum at a time $t > 0$ is the density $f(\cdot, t)$ on $(0, 1)$ of the limit, as $N \to \infty$, of the intensity measure of the derived-allele frequencies at time $t$: the measure that gives each Borel set $A \subseteq (0, 1)$ the expected number of loci whose derived-allele frequency lies in $A$. Then $f$ satisfies the forward equation

$$\frac{\partial}{\partial t} f(y, t) = -\frac{\partial}{\partial y}\bigl[a(y, t)\, f(y, t)\bigr] + \frac12\, \frac{\partial^2}{\partial y^2}\bigl[b(y, t)\, f(y, t)\bigr], \qquad 0 < y < 1,\ t > 0,$$

with the boundary conditions

$$\lim_{y \downarrow 0} y f(y, t) = \theta \lim_{x \downarrow 0} \frac{x}{b(x, t)}, \qquad \lim_{y \uparrow 1} f(y, t) \text{ finite},$$

and $f(y, t) \to h(y)$ as $t \downarrow 0$, so that $f(y, t) \to 0$ when every locus starts with the ancestral allele. Then $g(x, t) = x(1 - x) f(x, t)$ satisfies

$$\frac{\partial}{\partial t} g(x, t) = -x(1 - x)\, \frac{\partial}{\partial x}\Bigl[\frac{a(x, t)}{x(1 - x)}\, g(x, t)\Bigr] + \frac{x(1 - x)}{2}\, \frac{\partial^2}{\partial x^2}\Bigl[\frac{b(x, t)}{x(1 - x)}\, g(x, t)\Bigr]$$

with $\lim_{x \downarrow 0} g(x, t) = \theta \lim_{x \downarrow 0} x/b(x, t)$ and $\lim_{x \uparrow 1} g(x, t) = 0$. For the Wright–Fisher diffusion with genic selection $S \in \mathbb{R}$ and relative population size $\rho(t)$, that is $a(x, t) = Sx(1 - x)$ and $b(x, t) = x(1 - x)/\rho(t)$, this reads

$$\frac{\partial}{\partial t} g(x, t) = -Sx(1 - x)\, \frac{\partial}{\partial x} g(x, t) + \frac{x(1 - x)}{2\rho(t)}\, \frac{\partial^2}{\partial x^2} g(x, t), \qquad \lim_{x \downarrow 0} g(x, t) = \theta\rho(t), \qquad \lim_{x \uparrow 1} g(x, t) = 0.$$

## Depends on

- [Time-inhomogeneous martingale problem](../../fixation-and-absorption-in-the-wright-fisher-dif/time-inhomogeneous-martingale-problem.md)
- [Scale function of a one-dimensional diffusion](../../selection-duality-and-general-one-dimensional-di/scale-function.md)

## Proof depends on

- [The forward equation as an equation for measures](../../../../../Probability/stochastic-calculus/fokker-planck-equation/forward-equation-for-measures/forward-equation-as-a-measure-equation.md)

## Proof sketch

Evans, Shvets and Slatkin first take $a$, $b$ and $\rho$ constant (Section 3, (6)–(18)). The spectrum is then $f = f^o + \varphi_t$. Here $f^o(\cdot, t)$ is the density of the initial intensity moved forward by the semigroup $P_t$ of the diffusion, which satisfies the forward equation (6) with finite limits at $0$ and $1$ and tends to $h$ as $t \downarrow 0$. The density $\varphi_t$ is that of the contribution of the new mutations,

$$\Phi_t(dy) = \lim_{N \to \infty} 2N\, \frac{\theta}{2}\, \rho \int_0^t P_{t-s}\Bigl(\frac{1}{2N\rho}, dy\Bigr)\, ds = \frac{\theta}{2} \int_0^t \lambda_{t-s}(dy)\, ds,$$

(7) and (11), where, with $s$ normalized by $s'(0) = 1$, $P^{\uparrow}$ is the semigroup of the diffusion conditioned never to hit $0$, extended to start at $0$ ((8), (9)), and $\lambda_u(dy) = P^{\uparrow}_u(0, dy)/s(y)$ (10) is an entrance law for the diffusion's semigroup $P_t$, after Pitman and Yor (1982, Section 3), as the source cites them. Since $(\lambda_u)$ is an entrance law for $P_t$, $\varphi_t$ satisfies the forward equation (12). The boundary condition at $0$, (14)–(17), comes from the time reversal of Williams (1974), as the source cites it, which identifies the conditioned process started at $0$ and killed at its last visit to $y$ with the reversal of the process conditioned to hit $0$ before $1$, started at $y$ and killed at $0$, and from the occupation density $2y$ of Brownian motion started at $y$ and killed at $0$ (15), after the time change by the speed measure of the process conditioned to hit $0$ before $1$, which is asymptotic to $dx/b(x)$ near $0$ in the normalization of the speed measure of Rogers and Williams (2000), as the source cites them. The source obtains the time-dependent case (19)–(20) by taking $a$, $b$ and $\rho$ piecewise constant, applying the constant case on each piece, and passing to the limit.

## Remarks

When $a$ and $b$ are independent of time and $\rho \equiv 1$, the source solves the stationary form of the same boundary problem (Section 4, (23)–(31)); for the Wright–Fisher diffusion with selection $S$ its solution, (31), is $\theta e^{2S}(1 - e^{-2S(1 - x)})/((e^{2S} - 1)x(1 - x))$, and $\theta/x$ in the neutral case. The forward equation also gives the spectrum before an equilibrium is reached and while the population size and selection change (abstract). Related pages: [Sawyer–Hartl Poisson random field density](../prf-density.md), [ODE characterization of the Poisson random field density](../eq-prf-density-of-forward.md), [stationary solution for one population](../stationary-iff-eq-prf-density.md), [non-equilibrium allele frequency spectrum](../non-equilibrium-allele-frequency-spectrum.md) (after Kaj and Mugal 2016) and [multi-population diffusion for the joint allele-frequency density](../multipopulation-diffusion-with-migration-and-admixture.md).

The source writes $a$ for the drift and $b$ for the infinitesimal variance, as here (the linked scale-function page writes $b$ for the drift and $a$ for the variance), and its $\theta$ is $4N\mu$ for the mutation rate $\mu$ per gene copy per generation (Section 2). It states no regularity conditions on $a$, $b$ and $\rho$; the continuity and differentiability above are added hypotheses. Its equations (19) and (20) leave the boundary conditions at $t = 0$ unspecified; the initial condition above is the one it gives after (6) and (18).

## Expansion

Derived on this page, not stated in the source:

- Since $e^{2S}/(e^{2S} - 1) = 1/(1 - e^{-2S})$, the solution (31) is the [Sawyer–Hartl Poisson random field density](../prf-density.md) $\varphi_{\theta,\sigma}$ with $\sigma = S$; its weighted form is characterized by the stationary equation in [the ODE characterization of the Poisson random field density](../eq-prf-density-of-forward.md), and, by [the stationary solution for one population](../stationary-iff-eq-prf-density.md) with relative size $1$ and selection $S$, a time-constant solution of the forward equation whose weighted density tends to $c$ at $0$ and to $0$ at $1$ is $\varphi_{c,S}$.
- For constant size and selection ($\rho \equiv 1$, $a(x, t) = Sx(1 - x)$) and no derived allele at time $0$, [the non-equilibrium allele frequency spectrum](../non-equilibrium-allele-frequency-spectrum.md) gives the spectrum of the same model explicitly: there a population of $N$ gene copies receives mutations at rate $N\theta$ at frequency $1/N$, so that page's $N$ is $2N$ here, its $\theta$ is $\theta/2$ here and its $\gamma$ is $S$.
- For the Wright–Fisher diffusion with relative size $\nu = \rho$ and selection $\gamma = S$, the forward equation is the case $P = 1$ of the [multi-population diffusion for the joint allele-frequency density](../multipopulation-diffusion-with-migration-and-admixture.md), whose injection of new mutations at low frequency the boundary condition at $0$ makes precise.

## Sources

- S. N. Evans, Y. Shvets and M. Slatkin, Non-equilibrium theory of the allele frequency spectrum, *Theor. Popul. Biol.* 71 (2007), 109–119, <https://doi.org/10.1016/j.tpb.2006.06.005>, abstract, Section 2 (for $\theta = 4N\mu$) and Section 3, (6)–(22), with Section 4, (23)–(31), for the remarks. Section and equation numbers as in arXiv:q-bio/0604010v2, <https://arxiv.org/abs/q-bio/0604010v2>.
