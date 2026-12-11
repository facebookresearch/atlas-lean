# Bounded first-order variation on the stable and unstable tails

Suppose a smooth planar system has a homoclinic trajectory $s\mapsto\Phi(s,a)$ tending to its hyperbolic saddle at both ends, and add smooth time-periodic forcing of size $\varepsilon$. In the extended space with phase $\tau\in\mathbb R/(2\pi\mathbb Z)$, the stable and unstable manifolds of the continued periodic orbit have local parametrizations with expansions

$$\big(\Phi(s,a)+\varepsilon h^{\pm}(\tau,s)+o(\varepsilon),\ \tau\big).$$

Here $s$ is the real orbit-time parameter, and the remainder is taken as $\varepsilon\to0$ at fixed parameters. The stable coefficient $h^+$ is bounded along its tail $s\to+\infty$, and the unstable coefficient $h^-$ is bounded along its tail $s\to-\infty$. The assertion is local in the manifold coordinates; it gives neither a global graph nor uniform control of the remainder over both infinite tails.

## Depends on

- [Signed displacement of the unstable and stable branches on a normal line](signed-displacement-of-the-two-branches.md)
- [Is Saddle](../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/is-saddle.md)
- [Maximal MFlow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Maximal MFlow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md): on the regular unperturbed branch use orbit time to label the base point of a local manifold chart. The first variation is the parameter coefficient of the chart in these labels.

## Expansion

Attach the local parameter-dependent stable and unstable manifold charts of the continued hyperbolic periodic orbit from Theorem 12.10, used to control the corresponding tails in Lemma 13.3.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=346), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §13.3, Lemma 13.3, (13.19) and proof, p. 336; the parameter-dependent manifold parametrization invoked there is Theorem 12.10, p. 321.
