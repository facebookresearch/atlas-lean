# Return displacement over a common forcing and orbit period

Consider a smooth planar equation $\dot x=f(x)+\varepsilon g(t,x,\varepsilon)$ with forcing period $T>0$. Suppose the unperturbed field has an annulus filled by nonconstant periodic orbits, with period function $P(x)$. A base point $a$ in the annulus is resonant when $mT=nP(a)$ for some positive integers $m,n$, which can be taken relatively prime. Put $L=mT$.

At fixed forcing phase $t_0$, start at $x$ at elapsed time zero and solve with forcing argument $s+t_0$ at elapsed time $s$. If $X_{t_0}(L;x,\varepsilon)$ is the resulting position at elapsed time $L$, define

$$\Delta(x,\varepsilon)=X_{t_0}(L;x,\varepsilon)-x.$$

This is the displacement on the fixed-phase section after $m$ forcing periods; it uses the same elapsed time $L$ for nearby initial states. A zero corresponds to an $L$-periodic solution, not necessarily one of least period $L$.

## Depends on

- [The Euclidean plane](../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Maximal MFlow](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Is Periodic Orbit](../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/is-periodic-orbit.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=338), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §12.5, pp. 327–328, equations (12.65)–(12.69); the period annulus is described in §12.4, p. 324.
