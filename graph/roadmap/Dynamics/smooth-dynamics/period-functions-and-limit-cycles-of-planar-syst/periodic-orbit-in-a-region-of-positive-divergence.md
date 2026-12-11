# A periodic orbit in a region of positive divergence

Let $R=\{(x,y)\in\mathbb R^2:x^2+y^2>1/2\}$. Consider the planar system $(x',y')=F(x,y)$ with

$$
F(x,y)=(y+(x^2+y^2-1)x,\;-x+(x^2+y^2-1)y).
$$

The divergence of $F$ is $4(x^2+y^2)-2$, strictly positive throughout $R$. Nevertheless, the unit circle is a periodic orbit of this system contained in $R$.

## Depends on

- [Divergence of a vector field](../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Is Periodic Orbit](../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Unit circle in the plane](../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md)

## Expansion

Attach the check that $x=\sin t$, $y=\cos t$ solves the system on the unit circle, where it reduces to $x'=y$, $y'=-x$, as in Lebl, §8.4, Example 8.4.2, p. 374.

## Related topics

- [Strict-sign Bendixson criterion for planar systems](strict-sign-bendixson-criterion.md): $R$ is not simply connected.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §8.4, Example 8.4.5, p. 377 (region, divergence and closed trajectory); see also the system following Figure 8.11 in Example 8.4.2, p. 375 (unit circle as a closed trajectory).
