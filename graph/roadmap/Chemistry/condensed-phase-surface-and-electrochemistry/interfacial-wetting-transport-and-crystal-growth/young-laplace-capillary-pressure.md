# Young–Laplace Equation for Capillary Pressure

A fluid interface with constant surface tension $\gamma$ is in mechanical equilibrium exactly when the pressure jump across it equals $\gamma$ times twice its mean curvature, $\Delta p=\gamma(1/R_1+1/R_2)$; a closed embedded equilibrium interface without gravity is a round sphere with $\Delta p=2\gamma/R$.

Let $\Omega\subset\mathbb{R}^3$ be a bounded open set with $C^2$ boundary $\Sigma=\partial\Omega$, occupied by fluid at uniform pressure $p_{\mathrm{in}}$ and surrounded by fluid at uniform pressure $p_{\mathrm{out}}$, with constant surface tension $\gamma>0$ and no body forces. Let $\nu$ be the outward unit normal and let $\kappa_1,\kappa_2$ be the principal curvatures of $\Sigma$ with respect to $-\nu$, so that a sphere of radius $R$ has $\kappa_1=\kappa_2=1/R$; write $\kappa_i=1/R_i$ and $H=(\kappa_1+\kappa_2)/2$. Set $\Delta p=p_{\mathrm{in}}-p_{\mathrm{out}}$ and consider the free energy

$$
\mathcal{E}(\Omega)=\gamma\,\mathcal{H}^2(\partial\Omega)-\Delta p\,|\Omega| .
$$

(i) $\Sigma$ is a critical point of $\mathcal{E}$ under all smooth compactly supported normal variations, equivalently a critical point of area under volume-preserving variations with Lagrange multiplier $\Delta p/\gamma$, if and only if at every point of $\Sigma$

$$
\Delta p=\gamma\left(\frac{1}{R_1}+\frac{1}{R_2}\right)=2\gamma H .
$$

(ii) Consequently $H$ is constant on $\Sigma$. If $\Sigma$ is compact, connected and embedded, then by Alexandrov's theorem it is a round sphere of some radius $R>0$, and

$$
\Delta p=\frac{2\gamma}{R} .
$$

## Context

The Young–Laplace equation is the governing equation of static capillary surfaces: menisci, pendant and sessile drops, bubbles and capillary rise. Its constant-mean-curvature consequence underlies the Kelvin and Ostwald–Freundlich curvature corrections to phase equilibria.

## Depends on

None.

## Proof depends on

None.

## Expansion

For a normal variation $\Sigma_t=\{x+t\phi(x)\nu(x)\}$ with $\phi\in C_c^\infty(\Sigma)$, the first variation formulas $\frac{d}{dt}\mathcal{H}^2(\Sigma_t)|_{t=0}=\int_\Sigma 2H\phi$ and $\frac{d}{dt}|\Omega_t||_{t=0}=\int_\Sigma\phi$ give $\delta\mathcal{E}=\int_\Sigma(2\gamma H-\Delta p)\phi$, and the fundamental lemma of the calculus of variations yields (i) in both directions. The equivalence with the constrained area problem is the Lagrange multiplier rule on the manifold of hypersurfaces with fixed enclosed volume. Part (ii) is Alexandrov's theorem: by the moving-plane method, reflecting caps of $\Sigma$ across planes perpendicular to an arbitrary direction and applying the maximum principle and Hopf boundary lemma to the elliptic mean curvature equation shows that $\Sigma$ is symmetric about a plane in every direction, hence a sphere. Prerequisites are the first variation of area and volume for $C^2$ hypersurfaces, the mean curvature operator as a quasilinear elliptic operator in graph coordinates, the comparison principle for that operator, and the moving-plane argument itself.

## Sources

- [R. Finn, Equilibrium Capillary Surfaces, Springer (1986), Ch. 1](https://doi.org/10.1007/978-1-4613-8584-4)
