# The two Melnikov integrals for a periodically forced resonant orbit

Fix the forcing phase $t_0$ and a positive integer $n$. For a point $a$ of the unperturbed period annulus, let $x_s=\Phi(s,a)$, $w_s=f(x_s)$, $G_s=g(s+t_0,x_s,0)$, and $J(v_1,v_2)=(-v_2,v_1)$. Write $\Pi(s,0)$ for the principal solution of $\dot v=Df(x_s)v$. In the moving basis $w_s,Jw_s$, define $\alpha(s),\beta(s)$ by

$$\Pi(s,0)Jw_0=\alpha(s)w_s+\beta(s)Jw_s.$$

With $B(s)=\det(w_s,G_s)/(\beta(s)\|w_s\|^2)$, the two components are

$$M(t_0,a)=\int_0^{nP(a)} B(s)\,ds,\qquad N(t_0,a)=\int_0^{nP(a)}\left(\frac{w_s\cdot G_s}{\|w_s\|^2}-\alpha(s)B(s)\right)ds.$$

Here the unnormalized moving frame is used. At the resonant base point the upper integration limit is $mT$.

## Depends on

- [Transverse coefficient of the planar variational equation](../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/transverse-coefficient-of-the-variational-equation.md)
- [Return displacement over a common forcing and orbit period](resonant-fixed-time-displacement.md)
- [Planar determinant for Hippocrates' lunes](../../../Geometry/euclidean-geometry/area-and-volume/lune-of-hippocrates/det2.md)
- [Fundamental matrix of a linear system](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the principal matrix starts at the identity and is invertible; the flow transports $w_0$ to $w_s$, so the second transported vector has nonzero transverse coordinate.
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=338), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140 (2012), §12.5, p. 328, (12.71)–(12.73) and the following periodicity observation; §12.4, pp. 324–325, (12.44)–(12.46) for the moving frame.
