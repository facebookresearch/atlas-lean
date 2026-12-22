# Stommel–Arons abyssal circulation model

Stommel and Arons (1960) state that uniform upwelling out of a thin spherical abyssal ocean layer drives poleward interior Sverdrup flow everywhere, requiring a southward deep western boundary current whose transport reaches twice the polar source strength near the northern boundary.

Consider a steady linear geostrophic abyssal layer of constant depth $H > 0$ on the northern-hemisphere sector $\{(\lambda, \phi) : 0 < \lambda < \lambda_E,\ 0 < \phi < \pi/2\}$ of a sphere of radius $a > 0$ rotating at rate $\Omega > 0$, with $f(\phi) = 2\Omega\sin\phi$ and uniform upward velocity $w_0 > 0$ across the top of the layer. The interior horizontal velocity $(u, v)$ obeys the spherical planetary-geostrophic vorticity and mass balances

$$
\frac{2\Omega\cos\phi}{a}\,v = \frac{f(\phi)}{H}\,w_0, \qquad \frac{1}{a\cos\phi}\,\partial_\lambda u + \frac{1}{a\cos\phi}\,\partial_\phi(v\cos\phi) = -\frac{w_0}{H},
$$

with no normal flow $u(\lambda_E, \phi) = 0$ at the eastern wall. Stommel and Arons (1960, part I, Section 2, pp. 142–146; part II, Section 2), Pedlosky (1996, Chapter 7, Section 7.2) and Vallis (2017, Section 21.3.1) state that throughout the interior:

1. the meridional velocity is strictly poleward: $v(\lambda, \phi) = \frac{a w_0}{H}\tan\phi > 0$;
2. integrating the continuity equation westward from $\lambda = \lambda_E$ yields the strictly eastward zonal velocity

    $$
    u(\lambda, \phi) = \frac{2 a w_0}{H}\,(\lambda_E - \lambda)\,\cos\phi > 0,
    $$

    which flows away from the western wall everywhere in $(0, \lambda_E) \times (0, \pi/2)$;

3. the interior poleward volume transport across latitude $\phi$ is $T_I(\phi) = H a \cos\phi \int_0^{\lambda_E} v\,d\lambda = S_0\sin\phi$, where $S_0 = a^2 \lambda_E w_0$ is the total upwelling over the sector. Supplying the sector from a localized polar source of strength $S_0$ at $\phi = \pi/2$, mass conservation of the region poleward of latitude $\phi$ (whose upwelling loss is $S_0(1 - \sin\phi)$) requires a southward western boundary current of transport

    $$
    T_W(\phi) = S_0 - S_0(1 - \sin\phi) + T_I(\phi) = 2 S_0\sin\phi,
    $$

    which approaches $2 S_0$ as $\phi \to \pi/2^-$ (recirculating an additional transport $S_0$ from the poleward interior flow).

## Depends on

- [Sverdrup balance gives the meridional transport](../sverdrup-balance/sverdrup-transport.md)

## Proof depends on

- [Sverdrup balance gives the meridional transport](../sverdrup-balance/sverdrup-transport.md)

## Sources

- H. Stommel and A. B. Arons, *On the abyssal circulation of the world ocean. I. Stationary planetary flow patterns on a sphere*, Deep-Sea Res. 6 (1959/1960), 140–154, [DOI:10.1016/0146-6313(59)90065-6](https://doi.org/10.1016/0146-6313(59)90065-6), Section 2, pp. 142–146 (not read; unverified).
- H. Stommel and A. B. Arons, *On the abyssal circulation of the world ocean. II. An idealized model of the circulation pattern and amplitude in oceanic basins*, Deep-Sea Res. 6 (1959/1960), 217–233, [DOI:10.1016/0146-6313(59)90075-9](https://doi.org/10.1016/0146-6313(59)90075-9), Section 2 (not read; unverified).
- J. Pedlosky, *Ocean Circulation Theory*, Springer (1996), [DOI:10.1007/978-3-662-03204-6](https://doi.org/10.1007/978-3-662-03204-6), Chapter 7, Section 7.2 (not read; unverified).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417), Section 21.3.1 (not read; unverified).
