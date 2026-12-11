# The two Melnikov integrals for a periodically forced resonant orbit

Fix the forcing phase $t_0$ and a positive integer $n$. For a point $a$ of the unperturbed period annulus, let $x_s=\Phi(s,a)$, $w_s=f(x_s)$, $G_s=g(s+t_0,x_s,0)$, and $J(v_1,v_2)=(-v_2,v_1)$. Write $\Pi(s,0)$ for the principal solution of $\dot v=Df(x_s)v$. In the moving basis $w_s,Jw_s$, define $\alpha(s),\beta(s)$ by

$$\Pi(s,0)Jw_0=\alpha(s)w_s+\beta(s)Jw_s.$$

With $B(s)=\det(w_s,G_s)/(\beta(s)\|w_s\|^2)$, the two components are

$$M(t_0,a)=\int_0^{nP(a)} B(s)\,ds,\qquad N(t_0,a)=\int_0^{nP(a)}\left(\frac{w_s\cdot G_s}{\|w_s\|^2}-\alpha(s)B(s)\right)ds.$$

The velocity never vanishes on the orbit and the transported basis is invertible, so $\beta(s)\ne0$. At resonance the upper integration limit equals $mT$. The two integrals are periodic in $t_0$ with forcing period $T$.

## Depends on

- [Return displacement over a common forcing and orbit period](resonant-fixed-time-displacement.md)
- [Planar determinant for Hippocrates' lunes](../../../Geometry/euclidean-geometry/circles-and-conics/lune-of-hippocrates/det2.md)
- [Linear Solution Operator](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/linear-solution-operator.md)
- [Oriented interval integral](../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=338), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §12.5, p. 328, (12.71)–(12.73) and the following periodicity observation; §12.4, pp. 324–325, (12.44)–(12.46) for the moving frame.
