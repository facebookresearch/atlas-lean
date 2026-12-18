# Neu Theorem: No Like-Charge Attraction in Poisson-Boltzmann Theory

In nonlinear Poisson-Boltzmann theory, two mirror-image like-charged bodies in an electrolyte always repel: the force on each body pushes it away from the symmetry plane and is strictly positive.

Let $P=\{x\in\mathbb{R}^3:x\cdot e=0\}$ be a plane with unit normal $e$, let $K\subset\{x\cdot e>0\}$ be a nonempty compact set with smooth boundary, and let $K'$ be its mirror image under reflection through $P$. The electrolyte occupies $\Omega=\mathbb{R}^3\setminus(K\cup K')$ with uniform dielectric constant $\varepsilon>0$ (Gaussian units), ion species with bulk concentrations $c_j>0$, charges $q_j\neq 0$, $\sum_jq_jc_j=0$, at $\beta=1/(kT)>0$. The potential $\psi$ solves

$$
-\varepsilon\Delta\psi=4\pi\sum_jq_jc_je^{-\beta q_j\psi}\quad\text{in }\Omega,
$$

with either constant potential $\psi=\psi_0\neq 0$ on $\partial K\cup\partial K'$ or constant surface charge $\sigma\neq 0$ on both boundaries, and $\psi,\nabla\psi\to 0$ at infinity fast enough that the stress tensor is integrable on $P$ and its flux through large hemispheres vanishes. Assume the decaying solution is unique and $C^2$ in $\Omega$, $C^1$ up to the boundary. Let $\Pi(\psi)=kT\sum_jc_j(e^{-\beta q_j\psi}-1)$ be the excess osmotic pressure. Then the total force on $K$ (electric plus osmotic) satisfies

$$
F_K\cdot e=\int_P\left(\Pi(\psi)+\frac{\varepsilon}{8\pi}\lvert\nabla\psi\rvert^2\right)dA>0.
$$

## Context

Experiments show attraction between like-charged colloids in confinement, and this theorem proves that such attraction cannot come from mean-field electrostatics; it must arise from ion correlations or other effects beyond Poisson-Boltzmann theory. The same stress-tensor argument covers symmetric confined geometries.

## Depends on

None.

## Proof depends on

None.

## Expansion

The total stress $T=\frac{\varepsilon}{4\pi}(\mathbf{E}\otimes\mathbf{E}-\tfrac12\lvert\mathbf{E}\rvert^2I)-\Pi(\psi)I$ with $\mathbf{E}=-\nabla\psi$ is divergence free in $\Omega$ by the Poisson-Boltzmann equation, so the force on $K$ equals the flux of $T$ through $P$ closed by a hemisphere at infinity. Uniqueness and reflection symmetry force $\psi$ to be even across $P$, hence the normal field vanishes on $P$ and the normal-normal stress there is $-\Pi(\psi)-\frac{\varepsilon}{8\pi}\lvert\nabla\psi\rvert^2$, which gives the formula. Electroneutrality makes $\Pi$ convex with unique zero at $0$, so the integrand is nonnegative; strict positivity holds because $\psi$ cannot vanish identically on $P$ together with its normal derivative, by unique continuation for the analytic semilinear equation, and for constant potential the maximum principle further gives $\psi\psi_0>0$ throughout. Prerequisites are existence and uniqueness of decaying exterior solutions, the Maxwell and osmotic stress identity, decay estimates at infinity, and unique continuation.

## Sources

- J. C. Neu, Wall-mediated forces between like-charged bodies in an electrolyte, Phys. Rev. Lett. 82 (1999) 1072-1074. [doi:10.1103/PhysRevLett.82.1072](https://doi.org/10.1103/PhysRevLett.82.1072)
