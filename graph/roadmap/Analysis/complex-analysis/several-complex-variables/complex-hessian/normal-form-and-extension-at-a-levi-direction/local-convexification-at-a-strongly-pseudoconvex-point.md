# Strong pseudoconvexity allows local biholomorphic convexification

Let $U\subseteq\mathbb C^n$ be open with smooth boundary. If $U$ is strongly pseudoconvex at $p\in\partial U$, then a local biholomorphic change of coordinates fixing $p$ makes the image strongly convex at $p$ and at all nearby boundary points. For a defining function negative on the interior, the hypothesis is positive definiteness of its Levi form on the complex tangent at $p$. Strong convexity in the conclusion means positivity of the **real** Hessian of a local defining function negative on the image, on every nonzero real tangent vector to the transformed boundary. Neither a global coordinate change nor a neighborhood convexification under only weak pseudoconvexity is asserted.

## Depends on

- [Levi form on the complex tangent of an oriented boundary](../levi-form-on-a-boundary/oriented-boundary-levi-form.md)
- [Has Smooth Boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)
- [Real Hessian](../real-hessian.md)
- [Complex Hessian](../complex-hessian.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Inverse function theorem](../../../../calculus-in-normed-spaces/inverse-function-theorem.md): the inverse derivative is also complex linear.
- [Quadratic normal form of a smooth real hypersurface](quadratic-boundary-normal-form.md): center the coordinates at $p$. Strong pseudoconvexity makes all the tangential signs positive, so a defining function negative on the interior is $r(z,w)=\|z\|^2-\operatorname{Im}w+E(z,\operatorname{Re}w)$, where $E$ vanishes through order two. Keep $z$ fixed and set $w=W-iW^2$, with $W=u+iv$. This is a local biholomorphic change fixing zero, since its derivative there is the identity. Now $\operatorname{Im}w=v-u^2+v^2$, and composing $E$ with the change leaves its two-jet zero. The pulled-back defining function is $\rho(z,u,v)=-v+\|z\|^2+u^2-v^2+O(\|(z,u,v)\|^3)$. Since $d\rho(0)=-dv$, a real tangent vector at zero has the form $(\xi,a,0)$. Its Hessian value is $D^2\rho(0)[(\xi,a,0),(\xi,a,0)]=2(\|\xi\|^2+a^2)$. The $u^2$ term supplies positivity in the remaining real tangent direction; the negative $v^2$ term is normal to the boundary.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): if positivity failed arbitrarily near zero, there would be boundary points $x_j\to0$ and unit real tangents $T_j\in\ker d\rho(x_j)$ with $D^2\rho(x_j)[T_j,T_j]\le0$. The unit sphere is compact, so a subsequence converges to a unit vector $T$. Continuity of $d\rho$ gives $d\rho(0)T=0$, while continuity of $D^2\rho$ gives $D^2\rho(0)[T,T]\le0$. This contradicts the positive value on every unit tangent at zero.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=75), v4.5 (December 9, 2026), §2.3, Lemma 2.3.10, p. 75. Its proof is posed as an exercise in Exercise 2.3.15, with a hint to use the proof of Lemma 2.3.9, pp. 73–74. The particular substitution $w=W-iW^2$ and the tangential Hessian calculation above are our verification of the exercise, not a formula stated by Lebl. For the sign and tangent-space conventions, see Definitions 2.2.7, pp. 58–59, and 2.3.5, pp. 66–67.
