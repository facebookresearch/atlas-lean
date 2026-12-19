# Kamenev–Meerson extinction of an infectious disease as a large fluctuation

For an endemic SI infection with population turnover, extinction is a large fluctuation: the mean extinction time grows as $e^{N\mathcal{S}}$ with $\mathcal{S}$ the action of an instanton from the endemic point to the extinction line, and $\mathcal{S}$ scales quadratically in $R_0-1$ near threshold.

Let a stochastic SI model with births and deaths in a population of nominal size $N$ have reproduction number $R_0>1$ and ratio $\delta>0$ of infectious period to lifespan, and let the WKB approximation of its master equation give a Hamiltonian $H(q,p)$ on the extended phase space whose zero-energy trajectories include an instanton connecting the endemic fixed point to the extinction fixed point.

**Theorem (Kamenev and Meerson, 2008).** Under the hypotheses above, the mean time to extinction satisfies $\ln\mathbb{E}\tau=N\mathcal{S}(R_0,\delta)+o(N)$, where $\mathcal{S}$ is the action along the instanton, and near threshold

$$
\mathcal{S}(R_0,\delta)\asymp(R_0-1)^2\qquad(R_0\downarrow 1),
$$

with a universal quadratic crossover, while far from threshold $\mathcal{S}$ depends nontrivially on $\delta$ and is computed in closed form in the limits $\delta\to 0$ and $\delta\to\infty$.

## Depends on

None.

## Proof depends on

- [Freidlin–Wentzell quasipotential and Hamilton–Jacobi equation](../../../../Probability/large-deviations/multiscale-ldp-and-importance-sampling/freidlin-wentzell-small-noise-ldp/quasipotential-and-freidlin-wentzell-hamilton-jacobi.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stochastic SI model with turnover and its master equation.
2. WKB Hamiltonian, fixed points in the extended phase space and the instanton.
3. Action computation, near-threshold scaling and the limits of time-scale separation.

## Sources

- [A. Kamenev and B. Meerson, *Extinction of an infectious disease: A large fluctuation in a nonequilibrium system*, Physical Review E 77 (2008), 061107](https://doi.org/10.1103/PhysRevE.77.061107)
