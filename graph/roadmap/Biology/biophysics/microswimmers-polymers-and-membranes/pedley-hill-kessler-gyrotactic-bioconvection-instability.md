# Pedley-Hill-Kessler gyrotactic bioconvection instability

A uniform suspension of bottom-heavy swimming cells denser than water is linearly unstable even without a top-heavy density gradient: gyrotaxis focuses cells into downwelling fluid, and normal modes in a band of wavenumbers grow.

Let a dilute suspension of cells with uniform concentration $n_0>0$ fill an unbounded fluid of kinematic viscosity $\nu>0$, each cell of volume $v$ denser than the fluid by $\Delta\rho>0$ and swimming at speed $V_s>0$ in mean direction $\mathbf p$. The model couples the Boussinesq Navier-Stokes equations with buoyancy force density $-n\,v\,\Delta\rho\,g\,\mathbf k$, cell conservation $\partial_tn+\nabla\cdot(n(\mathbf u+V_s\mathbf p))=D\Delta n$ with prescribed diffusivity $D>0$, and deterministic gyrotaxis with reorientation time $B>0$, whose linearization is $\mathbf p=\mathbf k+B\,\boldsymbol\omega\times\mathbf k$ for vorticity $\boldsymbol\omega$.

**Theorem (Pedley, Hill and Kessler, 1988).** Under the hypotheses above, horizontal normal modes proportional to $e^{\sigma t+i\mathbf k_h\cdot\mathbf x}$ of the uniform state satisfy a dispersion relation $\sigma=\sigma(|\mathbf k_h|)$, and there is $k_c>0$ depending on $n_0v\Delta\rho g$, $B$, $V_s$, $D$ and $\nu$ such that

$$
\operatorname{Re}\sigma(k)>0\quad\text{for all }0<k<k_c .
$$

The unstable band disappears when $\Delta\rho=0$ or $B=0$.

## Depends on

None.

## Proof depends on

- [Buoyancy acceleration of a displaced Boussinesq parcel](../../../EarthScience/geophysical-fluid-dynamics/buoyancy-frequency-of-a-stratified-ocean/boussinesq-buoyancy-accel.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Continuum model coupling Boussinesq Navier-Stokes flow, cell conservation with swimming and prescribed diffusivity, and the deterministic gyrotactic orientation balance
2. Linearization about the uniform unbounded suspension with mean orientation p = k + B omega x k and normal-mode reduction
3. Dispersion relation and the band of unstable wavenumbers created by gyrotactic focusing in downwelling fluid

## Sources

- [T. J. Pedley, N. A. Hill and J. O. Kessler, *The growth of bioconvection patterns in a uniform suspension of gyrotactic micro-organisms*, J. Fluid Mech. 195 (1988), 223-237](https://doi.org/10.1017/S0022112088002393)
