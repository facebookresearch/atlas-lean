# Thermodynamic Length Bound and Minimal-Dissipation Protocols

In the linear-response regime, the mean excess work of a finite-time protocol is a quadratic form in the protocol velocity, so it is bounded below by the squared thermodynamic length divided by the duration, with equality exactly for constant-speed protocols.

Let $\Lambda\subset\mathbb{R}^m$ be open and let $\zeta:\Lambda\to\mathbb{R}^{m\times m}$ be continuous with $\zeta(\lambda)$ symmetric positive definite, the friction tensor, given in linear response by $\zeta_{ij}(\lambda)=\beta\int_0^\infty\langle\delta X_i(t)\,\delta X_j(0)\rangle_\lambda\,dt$ for the conjugate forces $X_i=-\partial_{\lambda_i}U$. Assume that for every $C^1$ protocol $\lambda:[0,\tau]\to\Lambda$ with $\tau>0$ the mean excess work is

$$
\langle W_{\mathrm{ex}}\rangle[\lambda]=\int_0^\tau\dot\lambda(t)^{\top}\zeta(\lambda(t))\,\dot\lambda(t)\,dt .
$$

Define the thermodynamic length $\mathcal L[\lambda]=\int_0^\tau\sqrt{\dot\lambda^{\top}\zeta(\lambda)\dot\lambda}\,dt$, which is invariant under reparametrization, and for $a,b\in\Lambda$ let $\mathcal D(a,b)$ be the infimum of $\mathcal L$ over $C^1$ curves in $\Lambda$ from $a$ to $b$. Then for every such protocol

$$
\langle W_{\mathrm{ex}}\rangle[\lambda]\ \ge\ \frac{\mathcal L[\lambda]^2}{\tau}\ \ge\ \frac{\mathcal D(\lambda(0),\lambda(\tau))^2}{\tau},
$$

with equality in the first inequality if and only if $t\mapsto\dot\lambda^{\top}\zeta(\lambda)\dot\lambda$ is constant on $[0,\tau]$. Moreover, the infimum of $\langle W_{\mathrm{ex}}\rangle$ over $C^1$ protocols of duration $\tau$ joining $a$ to $b$ equals $\mathcal D(a,b)^2/\tau$, and it is attained precisely by constant-speed reparametrizations of length-minimizing curves when such curves exist.

## Context

Thermodynamic length gives a geometric lower bound on dissipation in finite-time driving and identifies optimal protocols as geodesics; it is used to design efficient alchemical and pulling schedules in nonequilibrium free-energy calculations.

## Depends on

None.

## Proof depends on

None.

## Expansion

Positive definiteness makes $\sqrt{v^{\top}\zeta(\lambda)v}$ a continuous Riemannian norm on $\Lambda$, so $\mathcal L$ is a Riemannian length and $\mathcal D$ the associated distance. The Cauchy-Schwarz inequality on $L^2(0,\tau)$ applied to $1$ and $\sqrt{\dot\lambda^{\top}\zeta\dot\lambda}$ gives $\mathcal L^2\le\tau\int_0^\tau\dot\lambda^{\top}\zeta\dot\lambda\,dt$ with equality iff the integrand is constant. Any $C^1$ curve with nonvanishing velocity can be reparametrized to constant speed without changing its length, which attains equality, and taking the infimum over curves gives $\mathcal D^2/\tau$; curves with vanishing velocity are handled by approximation. The linear-response representation itself, with positive semidefiniteness of $\zeta$ from the spectral representation of the autocorrelation, is a physical input stated as a hypothesis. The prerequisites are the Cauchy-Schwarz equality case, reparametrization of $C^1$ curves by arc length, and basic properties of continuous Riemannian metrics.

## Sources

- D. A. Sivak, G. E. Crooks, Thermodynamic metrics and optimal paths, Phys. Rev. Lett. 108 (2012) 190602. [doi:10.1103/PhysRevLett.108.190602](https://doi.org/10.1103/PhysRevLett.108.190602)
- P. Salamon, R. S. Berry, Thermodynamic length and dissipated availability, Phys. Rev. Lett. 51 (1983) 1127-1130. [doi:10.1103/PhysRevLett.51.1127](https://doi.org/10.1103/PhysRevLett.51.1127)
