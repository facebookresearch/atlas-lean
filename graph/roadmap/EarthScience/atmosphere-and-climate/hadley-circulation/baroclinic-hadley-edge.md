# Held's two-layer estimate for the Hadley cell edge

Held proposes two competing limits on the reach of a Hadley cell: the edge from the [Held–Hou equal-area closure](held-hou-equal-area-closure.md) and the latitude where vertical wind shear reaches [two-layer baroclinic criticality](../../geophysical-fluid-dynamics/potential-vorticity-and-baroclinic-instability/phillips-baroclinic-instability-critical-shear.md).

Let $a,\Omega,g,H_0>0$ denote planetary radius, rotation rate, gravitational acceleration and mean upper-layer thickness. Let $\Delta_v>0$ be the fractional increase of potential temperature with height across the model layers, so that the reduced gravity is $g\Delta_v$. Neglect the zonal wind below the interface. Above it, assume that parcels [starting from rest at the equator conserve angular momentum](../../geophysical-fluid-dynamics/angular-momentum-in-the-general-circulation/angular-momentum-zonal-wind.md) as they move poleward to the edge.

Write $R=gH_0/(\Omega^2a^2)$ and measure angular distances from the equator in radians. For a given positive equal-area edge $\varphi_H$, **Held's combined edge estimate** uses the smaller of $\varphi_H$ and the small-angle scale $\varphi_{\rm BC}$ for the match between the upper wind and the critical shear:

$$
\varphi_{\rm BC}=(R\Delta_v)^{1/4},\qquad
\widehat{\varphi}=\min\{\varphi_H,\varphi_{\rm BC}\}.
$$

The fourth root defines a scale in this heuristic, not an exact instability latitude for a continuously stratified atmosphere.

## Depends on

- [Held–Hou equal-area closure for the axisymmetric Hadley cell](held-hou-equal-area-closure.md)
- [Zonal wind of a parcel conserving angular momentum from the equator](../../geophysical-fluid-dynamics/angular-momentum-in-the-general-circulation/angular-momentum-zonal-wind.md)
- [Phillips two-layer baroclinic instability and critical vertical shear](../../geophysical-fluid-dynamics/potential-vorticity-and-baroclinic-instability/phillips-baroclinic-instability-critical-shear.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Lu, Vecchi and Reichler express the baroclinic width scaling as proportional to $(NH_e/(\Omega a))^{1/2}$, with $N$ the vertically averaged buoyancy frequency and $H_e$ the local tropopause height. In this scaling, greater stability or a higher tropopause near the edge favours a wider cell (§4, paragraph 13, (2a), p. 3). They treat the explanation of [simulated widening](hadley-streamfunction-edge.md) by this mechanism as tentative (§5, paragraphs 17–18, p. 4).

## Sources

- I. M. Held and GFD/2000 Fellows, [*The General Circulation of the Atmosphere*](https://gfd.whoi.edu/wp-content/uploads/sites/18/2018/03/lectures2000_21464.pdf), Woods Hole Oceanographic Institution, 2000 proceedings, lecture 6, pp. 31–33, (38)–(41), and pp. 34, 36–37, especially the wind match and the proposed minimum on p. 36.
- J. Lu, G. A. Vecchi and T. Reichler, [*Expansion of the Hadley cell under global warming*](https://www.gfdl.noaa.gov/bibliography/related_files/jlu0701.pdf), Geophysical Research Letters 34 (2007), L06805, §§4–5, (2a) and paragraphs 13, 17–18, pp. 3–4.
