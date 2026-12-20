# A logarithmic boundary and area formula for the Cauchy–Green integral

Let $U\subset\mathbb C$ be bounded and open with positively oriented piecewise $C^1$ boundary. Let $g:\overline U\to\mathbb C$ be the restriction of a smooth function on a neighborhood of $\overline U$. For $z\in U$, set $L_z(\zeta)=\log|\zeta-z|^2$ off $z$, and write $dA=dx\,dy$ for ordinary area in the integration variable $\zeta=x+iy$. Then the Cauchy–Green integral

$$T_Ug(z)=\frac1\pi\int_U\frac{g(\zeta)}{z-\zeta}\,dA(\zeta)$$

has the representation

$$T_Ug(z)=\frac{1}{2\pi i}\int_{\partial U}g(\zeta)L_z(\zeta)\,d\bar\zeta+\frac1\pi\int_U (\partial_\zeta g)(\zeta)L_z(\zeta)\,dA(\zeta).$$

Here $\partial_\zeta g=(g_x-i g_y)/2$ is the **unbarred** derivative. The logarithm is real and single-valued, and the area integrals converge absolutely; no principal value or boundary value of $T_Ug$ is needed.

## Depends on

- [Cauchy Green Transform](../cauchy-green-transform-and-the-d-bar-equation/cauchy-green-transform.md): the normalization uses $1/(\pi(z-\zeta))$. Integrating over $U$ does not assume that the zero extension of $g$ outside $U$ is smooth.
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): the logarithm is evaluated at the positive real squared distance; its value at the omitted point does not enter the integrals.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the density is given by restriction from an open neighborhood, so its first derivatives are continuous up to the boundary.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): the original boundary retains the orientation with the region to its left.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): integrate the complex densities with respect to real planar Lebesgue measure.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): on the positive real axis the derivative of the real logarithm is $1/t$. Differentiating $L_z=\log((x-\operatorname{Re}z)^2+(y-\operatorname{Im}z)^2)$ gives $\partial_\zeta L_z=1/(\zeta-z)$, away from $z$.
- [Stokes’ theorem for a smooth manifold with boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): choose $r>0$ with $\overline D_r(z)\subset U$. Apply the planar boundary formula on $U\setminus\overline D_r(z)$ to $gL_z\,d\bar\zeta$. For smooth outer boundary this is Stokes applied to the real and imaginary parts. In general one needs the piecewise $C^1$ version. On the left one subtracts the integral on the counterclockwise circle from the integral on $\partial U$. On the right the differential is $((\partial_\zeta g)L_z+g/(\zeta-z))\,d\zeta\wedge d\bar\zeta$, since the repeated $d\bar\zeta$ term vanishes.
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): conjugating the small-circle integral turns $d\bar\zeta$ into $d\zeta$ without changing the modulus. Its magnitude is at most $2\pi r\,\max_{\overline U}|g|\,|\log r^2|$, which tends to zero: for $0<r<1$, $\log(1/r)=\int_1^{1/r}dt/t\le 2/\sqrt r$.
- [Locally Integrable cauchy Green Kernel](../cauchy-green-transform-and-the-d-bar-equation/locally-integrable-cauchy-green-kernel.md): the translated reciprocal is locally integrable in area. For $0<\rho=|\zeta-z|<1$ we also have $|\log\rho^2|=2\log(1/\rho)\le2/\rho$. Since $g$ and its first derivatives are bounded on $\overline U$, this controls both volume terms near $z$; away from $z$ their densities are bounded.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): let $r\downarrow0$ in the two area integrals. The indicator of the punctured region tends to one except at $z$, and the preceding absolute bounds give integrable majorants. Since $d\zeta\wedge d\bar\zeta=-2i\,dA$, the normalized boundary integral equals $-\pi^{-1}\int_U (\partial_\zeta g)L_z\,dA+T_Ug(z)$. Solving for $T_Ug(z)$ gives the stated representation.

## Expansion

Attach Green’s theorem for a bounded planar region with its full positively oriented piecewise $C^1$ boundary (Lebl, Theorem B.2, p. 206), applied after excising a closed disc in the proof of Lemma 4.4.6, pp. 141–142.

## Related topics

- [Green's theorem](../../../real-functions/multivariable-calculus/integration-in-several-variables/greens-theorem.md): this planar formula treats a single piecewise smooth Jordan boundary. The excised region has an additional interior boundary circle.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=142), v4.5 (December 9, 2026), §4.4, proof of Lemma 4.4.6, printed pp. 141–142, from Stokes on the punctured region through the logarithmic identity in Figure 4.4’s discussion. For the wedge and area convention see §4.1, p. 130; for Green’s theorem with positively oriented piecewise $C^1$ boundary see [Theorem B.2, p. 206](https://www.jirka.org/scv/scv.pdf#page=206).
