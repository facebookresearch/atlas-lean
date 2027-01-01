# Saturation energy balance for a neutral entraining plume

Singh and O'Gorman model a cloud ensemble by a plume that mixes with its surroundings but remains neutrally buoyant. In their simple model, neglecting virtual temperature effects makes the plume and ambient temperatures equal. They impose saturation in the plume above cloud base, not in its surroundings.

On a nonempty open interval $I$ of heights $z$ above cloud base, let $T_e(z)>0$ and $p(z)>0$ be ambient temperature and pressure. Write $q_e(z)$ for ambient [specific humidity](saturation-mixing-ratio-and-specific-humidity.md) and $q_e^*(z)$ for its saturation value at $T_e(z),p(z)$, with pressure above the saturation vapour pressure and both humidities in $[0,1)$. Let $\epsilon:I\to[0,\infty)$ be the entrainment rate per unit height. With positive constants $c_p$ (isobaric specific heat of air), $g$ (gravitational acceleration) and $L_v$ (latent heat for vaporization), write [moist static energy](moist-static-energy-conservation.md) evaluated at saturation as

$$
h_e^*(z)=c_pT_e(z)+gz+L_v q_e^*(z).
$$

For differentiable $h_e^*$, the model's **neutral plume balance** is the following condition on the environment:

$$
\frac{d h_e^*}{dz}(z)=-\epsilon(z)L_v\bigl(q_e^*(z)-q_e(z)\bigr)\qquad (z\in I).
$$

## Depends on

- [Saturation mixing ratio, specific humidity, and virtual temperature](saturation-mixing-ratio-and-specific-humidity.md)
- [Moist static energy conservation along hydrostatic adiabatic ascent](moist-static-energy-conservation.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. In their simulations Singh and O'Gorman found a much smaller integral of buoyancy for cloudy updrafts than the [CAPE of an undiluted parcel](cape-cin-and-parcel-updraft-bound.md), even as both increased with sea surface temperature (§2, pp. 4399–4400, Fig. 1a and paragraphs 8–9).

## Sources

- M. S. Singh and P. A. O'Gorman, [*Influence of entrainment on the thermal stratification in simulations of radiative-convective equilibrium*](https://pog.mit.edu/src/singh_entrainment_2013.pdf), Geophysical Research Letters 40 (27 August 2013), §3, paragraph 10 and §3.1, paragraph 11, p. 4400, (1)–(2). The condition is (2), using $q_e$ for their $q_{ve}$ and the energy formula in (1), not conservation for an unmixed parcel. The interval and ordinary derivative specify how to read the local equation; no initial value is prescribed.
