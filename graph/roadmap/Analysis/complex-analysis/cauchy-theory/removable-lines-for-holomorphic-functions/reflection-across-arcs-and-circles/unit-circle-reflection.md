# Meromorphic reflection of circle-valued boundary data

Let $U\subseteq\mathbb C\setminus\{0\}$ be a domain invariant under $z\mapsto1/\bar z$. Suppose $f$ is continuous on $U\cap\overline{\mathbb D}$, holomorphic on $U\cap\mathbb D$, and has modulus one at every point of $U\cap\partial\mathbb D$. Then $f$ extends meromorphically to $U$. Its values outside the unit circle are

$$F(z)=\frac{1}{\overline{f(1/\bar z)}}\qquad(z\in U,\ |z|>1),$$

where a zero in the denominator corresponds to the value $\infty$ on the Riemann sphere. On the original closed inner side $F=f$.

## Depends on

- [Is Plane Domain](../../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Open unit disc](../../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Meromorphic function on a region](../../isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md)

## Proof depends on

- [A Möbius map from the unit disk onto the upper half-plane](../../../geometric-function-theory/bij-on-cayley-ball-upper-half-plane.md): the Cayley map provides local coordinates that straighten the circle away from its chart pole.
- [Reflection from one real-analytic boundary arc to another](reflection-between-analytic-arcs.md): a possible way to fill in the circle argument; Lebl gives the exterior formula and hints at the Cayley transform, not a worked application of the preceding corollary.
- [Radial formula for reflection across the unit circle](radial-formula-for-unit-circle-reflection.md)

## Expansion


For $z\in U$ with $|z|>1$, invariance puts $1/\bar z$ in $U$, and the radial formula puts it in the open unit disk. The original function is holomorphic on their intersection $U\cap\mathbb D$. It remains to show in local Cayley coordinates that the exterior formula agrees with the holomorphic continuation across the circle, and to justify that the reflected zeros give poles.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §10.1, Corollary 10.1.4, exterior formula on p. 222, and Exercise 10.1.1, p. 223.
