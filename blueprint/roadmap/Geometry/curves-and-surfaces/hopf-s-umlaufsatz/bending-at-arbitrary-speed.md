# Signed bending at arbitrary speed

Let $c$ be a regular $C^2$ arc on a real interval in the oriented Euclidean plane. Write $v=\lVert c'\rVert>0$, $T=c'/v$, and $N=JT$, where $J(x,y)=(-y,x)$ in positively oriented orthonormal coordinates. The left normal $N$ exists even where the tangent does not turn. There are two rates to measure: how fast the tangent turns in the parameter $t$ and how fast it turns per unit distance. They need not agree.

## Depends on

- [Velocity of a plane curve](velocity.md)
- [Unit direction between two points](../../euclidean-geometry/polygons/illumination-of-mirrored-rooms/unit-direction.md) (from the origin to the velocity vector)
- [Oriented planar determinant](det2.md)
- [Length as the integral of speed](../../../Analysis/real-functions/multivariable-calculus/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [Tangent-angle lift for a unit-speed curve](is-tangent-angle-lift.md)
- [Signed curvature for such an angle](signed-curvature.md)

## Expansion

- The time turning rate $\omega=\langle T',N\rangle$ equals $\det(c',c'')/v^2$: in $c''=v'T+vT'$ the first term contributes nothing to the determinant with $c'=vT$.
- The signed curvature $k=\langle dT/ds,N\rangle$ in increasing arclength $s$ is $\omega/v=\det(c',c'')/v^3$, since $ds/dt=v$.
- For a $C^2$ change of parameter $t=\phi(u)$ with nonzero derivative, $\omega_{c\circ\phi}(u)=\phi'(u)\omega_c(\phi(u))$. The numerator of the time-rate formula gains a factor $(\phi')^3$ while squared speed gains a factor $(\phi')^2$.
- Under the same change, $k_{c\circ\phi}(u)=\operatorname{sgn}(\phi'(u))k_c(\phi(u))$: dividing the time rate by the new speed removes the magnitude of the change but retains its sign.
- On a compact segment $[a,b]$, if $T=(\cos\theta,\sin\theta)$ for a $C^1$ angle, then $\theta(b)-\theta(a)=\int_a^b k(t)v(t)\,dt$. Differentiating the displayed parametrisation of $T$ gives $\theta'=\omega$; the [fundamental theorem of calculus on an interval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1137-L1144) gives the increment without choosing an arclength parametrisation.

A rigid motion $x\mapsto Ax+p$ multiplies each signed rate by $\det A$: lengths are unchanged, while the oriented numerator changes sign under reflection. For instance, $c(t)=(\cos 2t,\sin 2t)$ has $c'(0)=(0,2)$ and $c''(0)=(-4,0)$. The determinant is $8$ and the speed is $2$: the tangent turns at rate $2$, but the signed curvature of this unit circle is $1$.

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*, M1 2025–26, §8.1.1, pp. 299–301](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=299). The squared-speed denominator on p. 301 gives the time rate; passing to arclength requires the additional division by speed above.
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, v7, §§6A–C, pp. 54–57](https://arxiv.org/pdf/2012.11814v7#page=54), for the oriented unit-speed frame and the tangent-angle increment.
