# Distance from a symmetric parallax baseline

Two observers see the same point source from opposite ends of a baseline. In the perpendicular-bisector geometry, half the angular displacement determines the source distance without knowing its luminosity.

Let the baseline have length $2b$ with $b>0$. Let the source be a distance $d>0$ from its midpoint along the perpendicular bisector. Define the parallax angle $p$ to be half the angle between the two lines of sight, with $p$ in radians. Then $0<p<\pi/2$, $p=\arctan(b/d)$, and $d=b/\tan p$. The full angular displacement is $2p$, not $p$. If the baseline is expressed in astronomical units, the formula returns a distance in astronomical units.

This is a Euclidean model with a stationary source and known baseline, not a distance estimator for a noisy or negative fitted parallax. Replacing $\tan p$ by $p$ is a small-angle approximation, not the exact inverse.

## Depends on

None.

## Proof depends on

None.

## Expansion

Bisect the isosceles triangle through the source and baseline midpoint. In either right triangle the side opposite the half-angle is the half-baseline, not the full baseline.

## Sources

- Andrew Fraknoi, David Morrison and Sidney C. Wolff, *Astronomy 2e* (OpenStax, 2022), [§19.2, triangulation and stellar parallax](https://openstax.org/books/astronomy-2e/pages/19-2-surveying-the-stars).
