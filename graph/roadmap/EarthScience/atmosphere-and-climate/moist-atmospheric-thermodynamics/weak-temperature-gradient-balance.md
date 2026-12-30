# Weak temperature gradient balance for dry static energy

Beucler, Cronin and Emanuel use a strict form of the WTG approximation (weak temperature gradient) for their free-tropospheric energy budget. They consider a nonrotating domain with deep ascent over a small cloudy fraction and slow sinking over the larger clear region. The domain spans only a small fraction of a Rossby deformation radius, and the time scale greatly exceeds the adjustment time of gravity waves. They use the clear-air value to represent domain-mean [dry static energy](moist-static-energy-conservation.md).

Let $p$ range over a nonempty open interval of positive pressures in this layer and $t$ over a nonempty open time interval. For the domain averages, take the following real fields of $(p,t)$:

- $s$, the sum of sensible and gravitational potential energies per unit mass;
- $\omega$, pressure velocity in pascals per second, averaging cloudy ascent and clear-air subsidence by their area fractions;
- $F_c$, the flux of $s$ due to convection, and $F_l,F_s$, the net longwave and shortwave fluxes, respectively, all in watts per square metre.

The model treats radiation as clear-sky, assigns the heating effects of hydrometeor condensation and evaporation to convection, and omits latent heat from fusion. Let $g>0$ be gravitational acceleration. Require the indicated partial derivatives to exist. The **strict WTG dry energy balance** in this model imposes, at each $(p,t)$,

$$
\frac{\partial s}{\partial t}=0,\qquad
\omega\frac{\partial s}{\partial p}
=g\left(\frac{\partial F_c}{\partial p}
       +\frac{\partial F_l}{\partial p}
       +\frac{\partial F_s}{\partial p}\right).
$$

## Depends on

- [Moist static energy conservation along hydrostatic adiabatic ascent](moist-static-energy-conservation.md)

## Proof depends on

None.

## Sources

- T. Beucler, T. Cronin and K. Emanuel, [*A Linear Response Framework for Radiative-Convective Instability*](https://texmex.mit.edu/pub/emanuel/PAPERS/Beucler_et_al_2018.pdf), Journal of Advances in Modeling Earth Systems 10 (2018), p. 1925, end of §1 (radiation), and §2.1, pp. 1925–1926 (scale assumptions, zero local tendency, first line of (1) and definitions immediately below). This is the energy part before linearization, with $F_c,F_l,F_s$ for the paper's fluxes indexed by DSE, LW and SW. The open intervals specify a pointwise reading without boundary conditions.
