# A nonnegative harmonic function at an isolated planar singularity

Let $p$ belong to an open subset $U$ of the complex plane. If $f:U\setminus\{p\}\to[0,\infty)$ is real-valued and harmonic, there exist a real-valued harmonic function $g$ on $U$ and a real constant $C\ge0$ such that

$$f(z)=g(z)-C\log|z-p|\qquad (z\in U\setminus\{p\}).$$

It is the remainder $g$ that is harmonic at $p$; the singular term has the indicated minus sign.

## Depends on

- [Is Harmonic On](../../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Harmonic functions on simply connected domains are real parts](../../exists-differentiable-on-re-eq-of-harmon.md): take local holomorphic functions with real part $f$; their differences on connected overlaps are constant, so their derivatives agree.
- [Laurent expansion on an annulus](../../../complex-analysis/cauchy-theory/laurent-expansion.md): expand the resulting single-valued derivative on the punctured disc; the primitive of the residue term is a local logarithm.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md): use a rotated slit to take a local primitive of $1/z$; no global logarithm on the punctured disc is assumed.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../../complex-analysis/cauchy-theory/isolated-singularities/riemann-removable-singularity.md): after multiplying the exponential of the negative holomorphic remainder by an integer power, nonnegativity gives a bounded holomorphic function to which removal applies.

## Expansion

Attach the primitive of the nonresidue Laurent terms (Proposition 4.4.3(ii)), the reality of the residue from single-valuedness of the real part, and the Exercise 5.2.21 step on p. 185: once the exponential of the negative holomorphic remainder is known to be meromorphic, exclude a pole and show that the remainder itself extends holomorphically.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.3.1, Theorem 7.3.2 (Bôcher), pp. 184–185; §7.1, Propositions 7.1.3(i) and 7.1.6, p. 167 (local real-part representation and uniqueness of conjugates up to a constant); §4.4, Proposition 4.4.3(ii), pp. 107–108 (the primitive formula is on p. 108); see also Exercise 5.2.21, p. 130, invoked on p. 185.
