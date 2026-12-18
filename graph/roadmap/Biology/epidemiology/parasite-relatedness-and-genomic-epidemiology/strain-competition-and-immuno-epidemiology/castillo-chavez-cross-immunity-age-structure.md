# Castillo-Chavez–Hethcote–Andreasen–Levin–Liu cross-immunity in two-strain epidemics

Two pathogen strains with partial cross-immunity can invade one another and coexist; a strain invades the other's endemic state exactly when its reproduction number, discounted by cross-immunity, exceeds one, and with age structure the coexistence state can lose stability to sustained oscillations.

Let a host population of constant size $1$ have birth and death rate $\mu>0$, and let strains $i\in\{1,2\}$ have transmission rates $\beta_i>0$ and recovery rates $\gamma_i>0$, with $R_i=\beta_i/(\gamma_i+\mu)>1$. Hosts recovered from strain $i$ are fully immune to it and are infected by strain $j\ne i$ at the reduced rate $\sigma_j\beta_j$, where $\sigma_j\in[0,1]$ is the cross-immunity coefficient ($\sigma_j=0$ is complete cross-protection). Let $E_i$ be the equilibrium at which only strain $i$ circulates, with susceptible fraction $1/R_i$ and strain-$i$-recovered fraction $\rho_i=\frac{\gamma_i}{\gamma_i+\mu}\bigl(1-\frac{1}{R_i}\bigr)$.

**Theorem (Castillo-Chavez, Hethcote, Andreasen, Levin and Liu, 1989).** Under the hypotheses above, strain $j$ can invade $E_i$ (the infected-$j$ eigenvalue at $E_i$ is positive) if and only if the invasion number exceeds one:

$$
\mathcal{R}_{j\mid i}=R_j\left(\frac{1}{R_i}+\sigma_j\,\frac{\gamma_i}{\gamma_i+\mu}\Bigl(1-\frac{1}{R_i}\Bigr)\right)>1 .
$$

If $\mathcal{R}_{1\mid 2}>1$ and $\mathcal{R}_{2\mid 1}>1$, the two strains coexist at a positive equilibrium. When the hosts are structured by age with proportionate mixing, there are age-dependent contact rates and cross-immunity coefficients for which this coexistence equilibrium is unstable and periodic solutions bifurcate from it through a Hopf bifurcation.

## Depends on

None.

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
- [Supercritical and subcritical planar Hopf bifurcation](../../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/supercritical-and-subcritical-hopf-bifurcation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-strain SIR model with partial cross-immunity, its invariant simplex and the single-strain equilibria $E_1$, $E_2$.
2. Linearization at $E_i$ in the strain-$j$ infected direction and the invasion numbers $\mathcal{R}_{j\mid i}$.
3. Mutual invasibility, existence of the coexistence equilibrium, and the age-structured characteristic equation producing a Hopf bifurcation.

## Sources

- [C. Castillo-Chavez, H. W. Hethcote, V. Andreasen, S. A. Levin and W. M. Liu, *Epidemiological models with age structure, proportionate mixing, and cross-immunity*, Journal of Mathematical Biology 27 (1989), 233-258](https://doi.org/10.1007/BF00275810)
