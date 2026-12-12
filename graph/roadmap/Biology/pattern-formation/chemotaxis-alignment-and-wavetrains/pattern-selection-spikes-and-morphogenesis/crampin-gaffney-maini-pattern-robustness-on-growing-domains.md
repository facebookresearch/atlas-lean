# Crampin-Gaffney-Maini theorem on the Turing mode band and pattern selection on slowly growing domains

In the frozen-length limit of slow uniform growth, the Neumann modes that are Turing-unstable at length $L$ are those with $k_-L/\pi < n < k_+L/\pi$, so the band moves to higher modes as the domain grows; peak doubling is observed numerically for the tested data.

Let $L(t) = L_0e^{\rho t}$ with $L_0, \rho > 0$ and let $u = (u_1, u_2)$, in the Lagrangian coordinate $X \in [0, 1]$, solve $\partial_t u_i + \rho u_i = \frac{D_i}{L(t)^2}\partial_X^2 u_i + f_i(u)$ with zero-flux boundary conditions, where $D_1, D_2 > 0$ and $f$ is smooth with a homogeneous steady state $u_0$, $f(u_0) = 0$, that is stable for the kinetics and Turing-unstable on fixed domains: with $J = f'(u_0)$ and $D = \operatorname{diag}(D_1, D_2)$, $\det(J - k^2D) < 0$ exactly for $k_-^2 < k^2 < k_+^2$, where $0 < k_- < k_+$.

**Theorem (Crampin–Gaffney–Maini 1999).** Under the hypotheses above, in the limiting calculation $\rho = 0$ at a frozen length $L$, the Neumann mode $\cos(n\pi X)$ of the linearization at $u_0$ is unstable if and only if $(n\pi/L)^2 \in (k_-^2, k_+^2)$, so the set of unstable mode numbers at length $L$ is

$$
\left\{ n \ge 1 : \frac{k_-L}{\pi} < n < \frac{k_+L}{\pi} \right\} ,
$$

which moves to higher modes as $L$ increases. This is a frozen-coefficient calculation: for $\rho > 0$ the dilution term changes the homogeneous trajectory, linear band membership does not decide nonlinear mode transitions, and spatially constant data stay constant. In the source's simulations for Schnakenberg kinetics with slow exponential growth, started from the small spatially nonuniform perturbations tested there, the selected pattern doubled its number of peaks at successive transitions ($1, 2, 4, \dots$) for each perturbation tried; this is a numerical observation for those data.

## Depends on

None.

## Proof depends on

- [Diffusion-driven instability (Turing 1952)](../../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/turing-instability.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reaction–diffusion with dilution on a uniformly growing domain in Lagrangian coordinates
2. Frozen-length limiting calculation and the linearization at the homogeneous state
3. Turing band of Neumann modes as a function of the length, and the numerically observed doubling sequence

## Sources

- [E. J. Crampin, E. A. Gaffney and P. K. Maini, *Reaction and Diffusion on Growing Domains: Scenarios for Robust Pattern Formation*, Bull. Math. Biol. 61 (1999), 1093-1120](https://doi.org/10.1006/bulm.1999.0131)
