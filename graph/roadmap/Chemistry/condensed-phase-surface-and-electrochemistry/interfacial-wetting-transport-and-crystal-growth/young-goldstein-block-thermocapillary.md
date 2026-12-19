# Marangoni Stress Condition and Young–Goldstein–Block Thermocapillary Migration

Surface-tension gradients exert a tangential stress on a fluid interface and drive Marangoni flow; a spherical drop in a uniform temperature gradient therefore migrates, at low Reynolds and Marangoni numbers, with the explicit Young–Goldstein–Block velocity.

Stress balance. Let a smooth interface $\Gamma$ separate an inner fluid $'$ from an outer fluid, with unit normal $n$ pointing into the outer fluid, Newtonian stress tensors $T=-pI+\tau$ and $T'=-p'I+\tau'$, and surface tension $\gamma$ a $C^1$ function of temperature or surfactant concentration on $\Gamma$. Let $P_s=I-nn^{\mathsf T}$ and $\nabla_s=P_s\nabla$. Force balance on every surface patch, with curvature $\kappa=\nabla_s\cdot n$, is equivalent to

$$
(T-T')\,n=\gamma\kappa\,n-\nabla_s\gamma ,
$$

so the tangential component is $P_s(\tau-\tau')n=-\nabla_s\gamma$: a nonzero surface gradient of $\gamma$ cannot be balanced by pressure and necessarily drives flow.

Migration. Let a drop of radius $R>0$, viscosity $\mu'>0$ and thermal conductivity $k'>0$ be suspended in an unbounded fluid of viscosity $\mu>0$ and conductivity $k>0$ with far-field temperature $T_\infty(x)=T_0+G\cdot x$, $G\in\mathbb{R}^3$ constant. Assume steady Stokes flow in both phases (zero Reynolds number), pure heat conduction with continuity of temperature and normal heat flux at the interface (zero Marangoni number), no gravity, a spherical interface (small capillary number), continuity of velocity, $\gamma=\gamma_0+\gamma_T(T-T_0)$ with constant $\gamma_T=d\gamma/dT$, and zero net force on the drop. Then the drop translates with velocity

$$
U=-\frac{2R\,\gamma_T\,G}{(2\mu+3\mu')\,(2+k'/k)} .
$$

In particular, when $\gamma_T<0$ the drop moves toward higher temperature, and $U$ is independent of $\gamma_0$.

## Context

The Marangoni condition governs surfactant-driven flows, tears of wine, thermocapillary convection in crystal growth melts and coating defects; the Young–Goldstein–Block velocity is the benchmark result for thermocapillary manipulation of drops and bubbles, especially in microgravity.

## Depends on

- [Young–Laplace Equation for Capillary Pressure](young-laplace-capillary-pressure.md)

## Proof depends on

- [Young–Laplace Equation for Capillary Pressure](young-laplace-capillary-pressure.md)

## Expansion

The stress condition follows from the balance of the tractions $Tn$ and $-T'n$ with the line force $\oint\gamma m\,dl$ along the patch boundary, converted by the surface divergence theorem $\oint\gamma m\,dl=\int(\nabla_s\gamma-\gamma\kappa n)\,dA$; its normal part with constant $\gamma$ is the Young–Laplace jump. For the drop, the conduction problem with flux continuity is solved by $l=1$ harmonics, giving interface temperature $T_0+3(2+k'/k)^{-1}G\cdot x$, so the surface tension gradient is proportional to $\gamma_T\,3/(2+k'/k)$. The Stokes problem is solved by the Hadamard–Rybczynski stream functions in the drop frame, with the tangential stress jump driven by $-\nabla_s\gamma$ and the zero-force condition fixing $U$, which yields the formula. Prerequisites are the surface divergence theorem on curved surfaces, separation of variables for Laplace's equation with transmission conditions, and the axisymmetric Stokes stream-function solution with force evaluation from the Stokeslet coefficient.

## Sources

- [N. O. Young, J. S. Goldstein, M. J. Block, The motion of bubbles in a vertical temperature gradient, J. Fluid Mech. 6 (1959) 350–356](https://doi.org/10.1017/S0022112059000684)
- [V. G. Levich, V. S. Krylov, Surface-tension-driven phenomena, Annu. Rev. Fluid Mech. 1 (1969) 293–316](https://doi.org/10.1146/annurev.fl.01.010169.001453)
