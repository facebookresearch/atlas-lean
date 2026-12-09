# Poisson snapshot theorem for birth–diffusion–death particles

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be open with compact closure, and let $\lambda > 0$ and $\mu \ge 0$. Particles are born at the points $0 > T_1 > T_2 > \dots$ of a stationary Poisson process of rate $\lambda$ on the negative half-line, at i.i.d. initial positions $\xi_i$ with a probability density $f$ on $\Omega$ (or, in one dimension, at a point source, as below). Each particle then follows, independently and in nondimensional units, the diffusion

$$ dX_i(t) = \alpha(X_i(t))\, dt + \sqrt{2}\, dB_i(t), \qquad t > T_i, \qquad X_i(T_i) = \xi_i , $$

where the drift $\alpha$ is measurable, the $B_i$ are standard $d$-dimensional Brownian motions, and the diffusion is a weak solution with continuous paths from every starting point. Every boundary point of $\Omega$ is regular for this diffusion: started there, it is almost surely outside $\Omega$ at arbitrarily small positive times. Each particle switches from active to inactive at rate $\mu$ (degradation) and is lost forever when it first exits $\Omega$. Let $N(A)$ count the particles that are still active and have not left $\Omega$ at the snapshot time $0$ and lie in $A \subseteq \Omega$.

**Theorem.** Almost surely $N(\Omega)$ is finite, and there is a measurable function $u \ge 0$, integrable on $\Omega$ and zero on $\partial\Omega$, that solves

$$ \mathcal{L}^* u - \mu u = -\lambda f \ \text{ in } \Omega, \qquad u = 0 \ \text{ on } \partial\Omega, \qquad \mathcal{L}^* u = -\nabla\cdot(\alpha u) + \Delta u , $$

in the transposition sense: for every $C^2$ function $h$ with compact support that vanishes on $\partial\Omega$, the function $u\,(\alpha\cdot\nabla h + \Delta h - \mu h)$ is integrable on $\Omega$ and

$$ \int_\Omega u\,(\alpha\cdot\nabla h + \Delta h - \mu h)\,dx = -\lambda \int_\Omega f\,h\,dx , $$

and such that for disjoint Borel sets $A_1, \dots, A_K \subseteq \Omega$ the counts $N(A_k)$ are independent with $N(A_k) \sim \mathrm{Pois}\big(\int_{A_k} u(x)\,dx\big)$.

The same holds in one dimension with $\Omega = (0,L)$, $L > 0$, drift zero on $\Omega$ and a point source at $z \in (0,L)$ (the source's (9), with $f$ replaced by $\delta_z$, so that the right side above is $-\lambda h(z)$). There, if $\mu > 0$, this $u$ satisfies, for $x \in (0,L)$,

$$ u(x) = \frac{\lambda}{\sqrt\mu}\,\frac{\sinh\big(\sqrt\mu\,\min\{x,z\}\big)\,\sinh\big(\sqrt\mu\,(L - \max\{x,z\})\big)}{\sinh\big(\sqrt\mu\,L\big)} $$

(the source's (10)).

## Sources

- Christopher E. Miles, Scott A. McKinley, Fangyuan Ding, Richard B. Lehoucq, "Inferring Stochastic Rates from Heterogeneous Snapshots of Particle Positions", Bulletin of Mathematical Biology 86 (2024), 74, <https://doi.org/10.1007/s11538-024-01301-4>. Published version of arXiv:2311.04880, cited next; locators there refer to the arXiv version.
- C. E. Miles, S. A. McKinley, F. Ding, R. B. Lehoucq, "Inferring stochastic rates from heterogeneous snapshots of particle positions", arXiv:2311.04880 (2023), Section 2.2 (stochastic model; Theorem 2.1 and Remark 2.2), Section 3 (one-dimensional analytical solution) and Section 4.1 (proof of Theorem 2.1). <https://doi.org/10.48550/arXiv.2311.04880>
