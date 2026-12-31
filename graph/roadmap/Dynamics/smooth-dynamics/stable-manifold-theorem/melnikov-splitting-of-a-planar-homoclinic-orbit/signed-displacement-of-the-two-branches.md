# Signed displacement of the unstable and stable branches on a normal line

Let $\dot x=f(x)$ be a smooth planar field with a hyperbolic saddle $p$ and a nonconstant trajectory $\gamma(s)=\Phi(s,a)$ tending to $p$ as $s\to\pm\infty$. Fix the regular point $a=\gamma(0)$, not the saddle. Consider a small smooth perturbation $\dot x=f(x)+\varepsilon g(\tau,x,\varepsilon)$ with $\dot\tau=1$ and forcing period $2\pi$. The phase lies in $\mathbb R/(2\pi\mathbb Z)$; on a fixed-phase section the return map advances time by one forcing period. Encode a phase offset $t_0$ by using $g(\tau-t_0,x,\varepsilon)$ and the section $\tau=0$.

The saddle continues to a periodic orbit. Take the **local intersections near $a$** of its unstable and stable branches in this section with the line $a+\mathbb R Jf(a)$, where $J(u_1,u_2)=(-u_2,u_1)$. Write their planar coordinates as $x^-(t_0,\varepsilon)$ and $x^+(t_0,\varepsilon)$, respectively. The signed splitting displacement in this convention is

$$\Delta_a(t_0,\varepsilon)=\det\!\big(f(a),x^-(t_0,\varepsilon)-x^+(t_0,\varepsilon)\big).$$

Here the unstable branch approaches the continued orbit backwards in time, the stable branch forwards. This displacement uses the unnormalized normal $Jf(a)$; it is neither an unsigned distance nor a displacement after one circuit of the homoclinic orbit.

## Depends on

- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Maximal MFlow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Is Saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Smooth normal cuts of the continued saddle branches](normal-cuts-of-the-continued-saddle-branches.md): the local choices of $x^-$ and $x^+$.
- [Planar determinant for Hippocrates' lunes](../../../../Geometry/euclidean-geometry/area-and-volume/lune-of-hippocrates/det2.md)

## Expansion

- Continuation of the periodic orbit with parameter-dependent stable and unstable manifold charts (Teschl, Theorem 12.10, p. 321).
- Independence of the germs of $x^-$ and $x^+$ at $\varepsilon=0$ from the chart size and the number of periods of transport, for sufficiently many periods.

## Related topics

- [Parameter-dependent local charts at a periodic orbit](../phase-tracking-at-periodic-orbits/local-manifold-charts-for-a-parameter-family.md)
- [A uniform two-cut error for the signed Melnikov normal distance](a-uniform-two-cut-error-for-the-signed-melnikov-normal-distance.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=346), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §13.3, pp. 334–335, (13.10), (13.12)–(13.13); §6.2, p. 188, for the smoothness convention for the flow.
