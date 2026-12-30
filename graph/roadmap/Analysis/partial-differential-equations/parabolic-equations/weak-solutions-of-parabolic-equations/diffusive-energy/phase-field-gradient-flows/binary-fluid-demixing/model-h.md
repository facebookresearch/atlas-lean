# Thermal fluctuations and momentum feedback in Model H

In Model H the velocity transports composition, while a chemical potential gradient exerts a force on the liquid. Thermal fluctuations enter through two different fluxes.

**Definition.** Consider an isothermal mixture of two symmetric components. Take an integer $d\ge 1$ and spacetime $Q=\mathbb R^d\times I$, with $I$ a nonempty open time interval. At $(x,t)\in Q$ write $u$ for velocity in $\mathbb R^d$, $p$ for scalar pressure and $\phi$ for composition. Physically $\phi$ represents the difference of local number densities divided by their sum, in $[-1,1]$. The polynomial model takes real arguments without imposing that bound.

Use constant density $\rho>0$, dynamic viscosity $\eta>0$, mobility $M>0$ and gradient coefficient $\kappa>0$. Use the local [Ginzburg–Landau expression](../ginzburg-landau-free-energy-and-phase-field-flows.md) for chemical potential $\mu$, here with bulk density $f(s)=as^2/2+bs^4/4$ for $s\in\mathbb R$, $a\in\mathbb R$, $b>0$. The drift, evaluated on smooth fields, and the forcing by a random current $J$ and random stress $S$ are specified by

$$
\begin{aligned}
\mu &= f'(\phi)-\kappa\Delta\phi,\\
\partial_t\phi+u\cdot\nabla\phi &= M\Delta\mu-\nabla\cdot J,\\
\rho\bigl(\partial_t u+(u\cdot\nabla)u\bigr)
&= -\nabla p+\eta\Delta u-\phi\nabla\mu+\nabla\cdot S,\\
\nabla\cdot u &=0.
\end{aligned}
$$

Let $g,h\in C_c^\infty(Q;\mathbb R)$ be test functions and put $B(g,h)=\int_Q gh\,dx\,dt$. Each $J_i$ and $S_{ij}$ is a random distribution on $Q$: on a probability space, almost every outcome gives a continuous linear functional on the test space, with measurable evaluations $J_i(g)$ and $S_{ij}(g)$. Indices range from $1$ to $d$. For each noise separately, every finite list of component and test pairs yields a centred multivariate Gaussian vector of evaluations, allowing singular covariance. For temperature $T\ge 0$ and Boltzmann constant $k_B>0$, the covariance entries are

$$
\begin{aligned}
\mathbb E[J_i(g)J_j(h)] &= 2k_BT M\,\delta_{ij}B(g,h),\\
\mathbb E[S_{ij}(g)S_{kl}(h)]
&=2k_BT\eta\,(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})B(g,h).
\end{aligned}
$$

Here $\delta_{ij}$ is the Kronecker symbol and $\mathbb E$ denotes expectation. The divergences act by testing:

$$
(\nabla\cdot J)(g)=-\sum_{j=1}^d J_j(\partial_{x_j}g),\qquad
(\nabla\cdot S)_i(g)=-\sum_{j=1}^d S_{ij}(\partial_{x_j}g).
$$

Only marginal noise laws are specified. There is no assumption about cross-covariance or independence between current and stress, and no assertion of a solution to the stochastic equations. Suppressing both noises gives the deterministic model. Suppressing flow instead and retaining the composition current gives Model B.

## Depends on

- [Phase-field energy and chemical potential](../ginzburg-landau-free-energy-and-phase-field-flows.md)
- [Smooth tests with compact support](../../../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Differentiating a distribution by testing](../../../../../../distributions/distributional-derivatives/exists-fderiv-distribution.md)
- [Multivariate Gaussian law](../../../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)

## Proof depends on

None.

## Sources

- Cates, M. E.; Tjhung, E. [*Theories of binary fluid mixtures: from phase-separation kinetics to active emulsions*](https://api.repository.cam.ac.uk/server/api/core/bitstreams/2bf20467-f370-4056-9002-f60e83b75935/content), J. Fluid Mech. 836 (2018), P1. Read as the accepted manuscript, University of Cambridge repository, doi:10.17863/CAM.17827. See §2, pp. 3–4, (2.1)–(2.3) and (2.6) for the fluid and composition conventions; §§3.1–3.3, pp. 5–7, (3.2), (3.5) and (3.8)–(3.10) for the free energy and force; §4, pp. 7–9, (4.1)–(4.10) for the coupled and no-flow models. The choice of $Q$ and the test-space formulation here specify how to interpret the delta covariances (4.7)–(4.8).
