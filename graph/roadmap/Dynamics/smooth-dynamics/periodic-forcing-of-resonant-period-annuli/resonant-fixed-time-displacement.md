# Return displacement over a common forcing and orbit period

Consider a smooth planar equation $\dot x=f(x)+\varepsilon g(t,x,\varepsilon)$ with forcing period $T>0$. Suppose the unperturbed field has an annulus filled by nonconstant periodic orbits, with period function $P(x)$. A base point $a$ in the annulus is resonant when $mT=nP(a)$ for some positive integers $m,n$, which can be taken relatively prime. Put $L=mT$.

Fix the forcing phase $t_0$. For initial states $x$ and parameters $\varepsilon$ near $(a,0)$ for which the solution exists through elapsed time $L$, start at $x$ and evaluate the forcing at $s+t_0$ at elapsed time $s$. If $X_{t_0}(L;x,\varepsilon)$ is the resulting position at elapsed time $L$, define

$$\Delta(x,\varepsilon)=X_{t_0}(L;x,\varepsilon)-x.$$

This is the displacement on the fixed-phase section after $m$ forcing periods; it uses the same elapsed time $L$ for nearby initial states. A zero corresponds to an $L$-periodic solution, not necessarily one of least period $L$.

## Depends on

- [Period annulus of a planar system](../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/period-annulus-of-a-planar-system.md): the period written $T(a)$ there is denoted $P(a)$ here.
- [The Euclidean plane](../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Maximal MFlow](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md): use the spatial component of the flow of the extended autonomous field $(\dot x,\dot\tau)=(f(x)+\varepsilon g(\tau,x,\varepsilon),1)$ on its domain, starting at $(x,t_0)$.
- [Is Periodic Orbit](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=338), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140 (2012), §12.5, pp. 327–328, equations (12.65)–(12.69); the period annulus is described in §12.4, p. 324.
