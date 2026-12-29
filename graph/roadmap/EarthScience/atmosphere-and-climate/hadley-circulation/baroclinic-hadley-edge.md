# Baroclinic shear threshold for a Hadley cell with equatorial ascent

The small-angle calculation compares the upper wind of a Hadley cell with the threshold for baroclinic instability in a local model.

Let $a,\Omega,g>0$ be the planetary radius, rotation rate and gravitational acceleration. Take two homogeneous, incompressible layers of equal reference depth $H_0>0$, with reduced gravity $g'=g\Delta_v$ for a fixed fractional increase $\Delta_v>0$ of potential temperature between layers. Measure angular distance $\varphi$ from the equator in radians, with $0<\varphi<\pi/2$.

Use a local, inviscid, quasi-geostrophic $\beta$-plane at each such latitude. Treat the basic zonal winds as uniform within each local layer: the lower wind is zero and the upper wind is the [wind conserving angular momentum from equatorial rest](../../geophysical-fluid-dynamics/angular-momentum-in-the-general-circulation/angular-momentum-zonal-wind.md). For Coriolis parameter $f$ and its northward derivative $\beta$, take as input the [Phillips shear threshold](../../geophysical-fluid-dynamics/potential-vorticity-and-baroclinic-instability/phillips-baroclinic-instability-critical-shear.md) $\beta/F$ with $F=f^2/(g'H_0)$. This threshold allows normal modes with arbitrary real horizontal wavenumbers $k>0$ zonally and $l\in\mathbb R$ meridionally. Equality marks the threshold, not a growing mode.

For small angles use $|f|=2\Omega\varphi$, $\beta=2\Omega/a$ and upper wind $\Omega a\varphi^2$. If this upper wind equals the critical shear at $\varphi$, that is,

$$
\Omega a\varphi^2=\frac{gH_0\Delta_v}{2\Omega a\varphi^2},
$$

then the matching latitude in this approximation is

$$
\varphi=\left(\frac{gH_0\Delta_v}{2\Omega^2 a^2}\right)^{1/4}.
$$

## Depends on

- [Zonal wind of a parcel conserving angular momentum from the equator](../../geophysical-fluid-dynamics/angular-momentum-in-the-general-circulation/angular-momentum-zonal-wind.md)
- [Phillips two-layer baroclinic instability and critical vertical shear](../../geophysical-fluid-dynamics/potential-vorticity-and-baroclinic-instability/phillips-baroclinic-instability-critical-shear.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Held gives $(gH_0\Delta_v/(\Omega^2 a^2))^{1/4}$ as an order-of-magnitude estimate. The notes suggest taking the smaller of that estimate and the [Held–Hou equal-area edge](held-hou-equal-area-closure.md), but question the physical basis of this prescription (lecture 6, pp. 36–37). Lu, Vecchi and Reichler express the baroclinic width scaling as proportional to $(NH_e/(\Omega a))^{1/2}$, with $N$ the vertically averaged buoyancy frequency and $H_e$ the local tropopause height. In this scaling, greater stability or a higher tropopause near the edge favours a wider cell (§4, paragraph 13, (2a), p. 3). They treat the explanation of [simulated widening](hadley-streamfunction-edge.md) by this mechanism as tentative (§5, paragraphs 17–18, p. 4).

## Sources

- S. A. Hill, S. Bordoni, J. L. Mitchell and J. M. Lora, *Interpreting Seasonal and Interannual Hadley Cell Descending Edge Migrations via the Cell-Mean Rossby Number*, Journal of Climate 38 (2025), 5505–5520. [Author version, arXiv:2411.14544v2](https://arxiv.org/abs/2411.14544v2), §2, (2)–(6) and footnote 1, pp. 2–3, for equatorial ascent with conserved angular momentum, before empirical rescaling; §3c, p. 5, for the constant model parameters.
- I. M. Held and GFD/2000 Fellows, [*The General Circulation of the Atmosphere*](https://gfd.whoi.edu/wp-content/uploads/sites/18/2018/03/lectures2000_21464.pdf), Woods Hole Oceanographic Institution, 2000 proceedings, lecture 6, pp. 31–33, (38)–(41), and pp. 36–37, for the dimensional shear, layer depth convention and proposed minimum.
- J. Lu, G. A. Vecchi and T. Reichler, [*Expansion of the Hadley cell under global warming*](https://www.gfdl.noaa.gov/bibliography/related_files/jlu0701.pdf), Geophysical Research Letters 34 (2007), L06805, §§4–5, (2a) and paragraphs 13, 17–18, pp. 3–4.
