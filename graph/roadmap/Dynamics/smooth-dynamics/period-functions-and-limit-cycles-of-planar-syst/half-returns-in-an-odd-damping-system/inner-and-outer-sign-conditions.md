# Inner and outer sign conditions

Consider the planar equations $x'=y-f(x)$ and $y'=-x$, with $f:\mathbb R\to\mathbb R$ continuously differentiable. The sign and symmetry assumptions for the periodic-orbit test are:

- $f$ is odd: $f(-x)=-f(x)$.
- For some $0<\alpha\le\beta$, $f(\alpha)=f(\beta)=0$, $f(x)<0$ on $0<x<\alpha$, and $f(x)>0$ on $x>\beta$.
- $\liminf_{x\to+\infty}f(x)>0$.

The extra monotonicity assumption for uniqueness is that $f$ is increasing on $x>\alpha$, with $\beta=\alpha$. Without that assumption no monotonicity or sign on $(\alpha,\beta)$ is imposed.

## Depends on

- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=227), author’s preliminary version for AMS Graduate Studies in Mathematics 140, §6.2, p. 188, standing regularity convention after (6.7); §7.2, p. 216, (7.26) and conditions (i)–(iv) following Theorem 7.5.
