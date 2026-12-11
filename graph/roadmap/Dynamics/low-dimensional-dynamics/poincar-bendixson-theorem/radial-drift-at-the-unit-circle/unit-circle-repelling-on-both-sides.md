# A periodic unit circle that repels on both sides

Consider instead the real planar system

$$x'=y+(x^2+y^2-1)x,\qquad y'=-x+(x^2+y^2-1)y.$$

The unit circle is a repelling limit cycle. Every solution with initial radius strictly between zero and one spirals toward the stationary origin in forward time. Every solution starting outside the circle moves outward with unbounded radius along its maximal forward interval. Thus changing the radial factor from a square to its first power changes the behavior on the inside, even though the motion on the circle itself is unchanged.

## Depends on

- [The Euclidean plane](../plane.md)
- [Unit circle in the plane](../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md)
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/is-periodic-orbit.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md): for $r>0$ the corresponding radius satisfies $\dot r=r(r^2-1)$ with the same clockwise angular velocity. The radius strictly decreases between zero and one and increases above one. Any possible positive interior limit or finite exterior limit would leave $|\dot r|$ bounded away from zero.
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md): nonzero interior orbits cannot cross the origin by uniqueness and stay bounded for all forward times. Exterior orbits cannot stop at a finite radius at a finite endpoint.

## Related topics

- [A periodic unit circle that attracts only from the inside](unit-circle-attracting-only-from-inside.md): squaring the radial factor preserves the same orbit but reverses the direction of radial drift inside it.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §8.4, Example 8.4.2, discussion following Figure 8.11, p. 375. Compare Example 8.4.5, p. 377, which instead considers the divergence on a region with a hole.
