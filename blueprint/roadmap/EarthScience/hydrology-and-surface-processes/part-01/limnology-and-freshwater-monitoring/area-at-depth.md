# The lake's area at depth

Fix a water-surface elevation and a measurable lake footprint of finite horizontal area. At horizontal location $x$, assume the water fills one uninterrupted column from the surface to the bed at depth $d(x)$; the model does not include submerged overhangs or cavities. Let the depth be bounded, measurable and nonnegative. At depth $z\geq 0$, the **hypsographic area** $A(z)$ is the horizontal area of the set of locations with $d(x)\geq z$.

A sounding tells you how far down the bottom is at one point. A bathymetric map shows how much lake extends that deep. The definition uses **absolute** area (m²), not the fraction of surface area shown on some plots. A flat bed may give a nonzero area at its exact depth; one endpoint does not change a layer volume.

## Reading the curve

For depths $0\leq a<b$ the water between them has volume

$$
V(a,b)=\int_a^b A(z)\,dz.
$$

Think of stacking horizontal sheets of water: the area shrinks as you pass below shallower parts of the bed. An area in m² times an increment of depth in m contributes m³. To use an area curve reported as a fraction, multiply by the surveyed surface area first. Finite contour readings still need an interpolation or a bathymetric model; the integral does not supply the missing shape.

For example, a terraced basin with horizontal area 300 m² throughout the first 2 m and 100 m² throughout the next 2 m has layer volumes of 600 and 200 m³. The single interface has no volume. Equal depth intervals here enclose very different amounts of water.

## Depends on

None.

## Proof depends on

None.

## Sources

- Rounds, Vitense and Hansen, [“Digitizing lake bathymetric data using ImageJ” (2023), Fig. 1A–B and Discussion](https://doi.org/10.1002/lom3.10569): a bathymetric map and its area-at-depth curve, and volume by integrating hypsography.
- OpenStax, [*Calculus*, vol. 2, §2.2, “Volume and the Slicing Method”](https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing): the cross-sectional area integral.
