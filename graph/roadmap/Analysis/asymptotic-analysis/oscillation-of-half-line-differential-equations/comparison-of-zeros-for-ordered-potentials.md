# Comparison of zeros for ordered potentials

Let $q_0,q_1$ be continuous real functions on an open interval $J$, with $q_1(x)\le q_0(x)$ for every $x\in J$. For $j=0,1$ let $u_j$ be a real $C^2$ solution of $-u_j''+q_j u_j=0$ on $J$ that is not identically zero there. Take $c,d\in J$ with $c<d$, and let $W(x)=u_1(x)u_0'(x)-u_1'(x)u_0(x)$. At each $s\in\{c,d\}$ assume that $u_0(s)=0$ or $W(s)=0$.

Then $u_1$ has a zero in $(c,d)$ unless $u_1=\alpha u_0$ throughout $(c,d)$ for some nonzero real constant $\alpha$. If the solutions are proportional there, then $q_1=q_0$ throughout $(c,d)$.

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Wronskian](../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): for the ordered pair $(u_1,u_0)$.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Prüfer coordinates of a nonzero solution](../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md)
- [Differential equations for the Prüfer phase and radius](../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/phase-and-radius-differential-equations.md)
- [The Prüfer phase crosses half-turns upwards](../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/upward-half-turn-crossings.md): for the endpoint condition $u_0(s)=0$ and interior zeros of the solutions.
- [The mixed Wronskian vanishes exactly at alignment of the two boundary states](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-comparison-theorem/relative-oscillation-by-wronskians/relative-phase-at-a-zero-of-the-mixed-wronskian.md): for the endpoint condition $W(s)=0$.
- [Ordered differential residuals preserve order and any strict separation](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/order-comparison-for-scalar-equations/comparison-under-ordered-differential-residuals.md): for comparison of the two lifted phases.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=181), AMS Graduate Studies in Mathematics 140, §5.5, pp. 170–171, Theorem 5.20, specialized to unit leading coefficients and zero spectral parameters; see (5.96)–(5.97) on p. 171 for the Wronskian; §5.3, p. 153, (5.43)–(5.45).

## Related topics

- [Sturm separation theorem](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-separation.md)
