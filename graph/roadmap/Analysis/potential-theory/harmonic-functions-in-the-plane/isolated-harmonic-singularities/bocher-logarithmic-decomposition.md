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
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../../complex-analysis/cauchy-theory/isolated-singularities/riemann-removable-singularity.md): after multiplying the exponential of the negative holomorphic remainder by an integer power, nonnegativity gives a bounded holomorphic function to which removal applies.

## Expansion

Attach the termwise Laurent primitive, the reality of its logarithmic coefficient and the exponential removability argument invoking Exercise 5.2.21 in the proof of Theorem 7.3.2, pp. 184–185.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.3.1, Theorem 7.3.2 (Bôcher), pp. 184–185; §7.1, Proposition 7.1.6, p. 167, and §4.4, Proposition 4.4.3, p. 107, for the local conjugates and Laurent-series calculus used in the proof.
