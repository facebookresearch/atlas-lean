# A periodic unit circle that attracts only from the inside

Consider the real planar system

$$x'=y+(x^2+y^2-1)^2x,\qquad y'=-x+(x^2+y^2-1)^2y.$$

The unit circle is a periodic orbit, traced by $(\sin t,\cos t)$. A solution with initial radius $0<r_0<1$ spirals outward toward the circle as $t\to\infty$. A solution with $r_0>1$ spirals outward with unbounded radius along its maximal forward interval. The origin is stationary. Thus the circle is a limit cycle approached from inside, but is not an asymptotically stable cycle. Approach here means that the distance to the circle tends to zero.

## Depends on

- [The Euclidean plane](../plane.md)
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Unit circle in the plane](../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): the radial term points outward on either side: differentiating $r^2=x^2+y^2$ gives $\dot r=r(r^2-1)^2$ for $r>0$, while the tangential part has angular velocity $-1$. Inside, the increasing radius cannot have a limit strictly between $r_0$ and $1$, since its derivative would then stay bounded away from zero.
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md): the polynomial radial right-hand side is locally Lipschitz. Solutions meeting at a time agree locally in both time directions (apply the estimate with initial difference zero, also to the reversed equation), so a nonconstant radial solution cannot reach either equilibrium radius in finite time.
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md): A bounded forward trajectory on the whole plane cannot end at a finite forward time; an exterior radius cannot have a finite limit above one by the same radial sign argument.
- [Poincaré–Bendixson theorem](../poincare-bendixson.md): the forward orbit from a nonzero interior point stays in a compact annulus with no zero of the field. The theorem applies there, not to an escaping exterior orbit.

## Related topics

- [Quintic Hopf normal form and its bistable window](../../../../Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/noise-driven-multistability/quintic-hopf-phase-portrait.md): at the fold parameters $\lambda=2$, $\beta=-1$, its radial field is $-r(r^2-1)^2$, the time reverse of this radial equation. Its forward unit circle attracts from outside rather than inside.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §8.4, Example 8.4.2, pp. 374–375 and Figure 8.11, p. 375; the convention for a limit cycle is on pp. 373–374. Pinned Mathlib gives the [sine derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L331 "Real.hasDerivAt_sin") and [cosine derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L372 "Real.hasDerivAt_cos").
