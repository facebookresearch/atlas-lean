# A nonnegative harmonic function at an isolated planar singularity

Let $p$ belong to an open subset $U$ of the complex plane. If $f:U\setminus\{p\}\to[0,\infty)$ is real-valued and harmonic, there exist a real-valued harmonic function $g$ on $U$ and a real constant $C\ge0$ such that

$$f(z)=g(z)-C\log|z-p|\qquad (z\in U\setminus\{p\}).$$

It is the remainder $g$ that is harmonic at $p$; the singular term has the indicated minus sign.

## Depends on

- [Is Harmonic On](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Harmonic functions on simply connected domains are real parts](../../exists-differentiable-on-re-eq-of-harmon.md): take local holomorphic functions with real part $f$; their differences on connected overlaps are constant, so their derivatives agree.
- [Laurent expansion on an annulus](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md): expand the resulting single-valued derivative on the punctured disc; the primitive of the residue term is a local logarithm.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): use a rotated slit to take a local primitive of $1/z$; no global logarithm on the punctured disc is assumed.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md): after multiplying the exponential of the negative holomorphic remainder by an integer power, nonnegativity gives a bounded holomorphic function to which removal applies.
- [A holomorphic primitive for the nonresidue Laurent terms](primitive-of-nonresidue-laurent-terms.md)
- [Logarithmic decomposition of a harmonic function on a punctured disc](harmonic-logarithmic-decomposition-on-a-punctured-disc.md)
- [The exponential of a holomorphic function at an isolated singularity](exponential-at-an-isolated-singularity.md)
- [Removal of a holomorphic singularity under a logarithmic lower bound on the real part](holomorphic-removal-under-a-logarithmic-lower-bound.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*, v1.10, §7.3.1, Theorem 7.3.2 and proof, pp. 184–185](https://www.jirka.org/ca/ca.pdf#page=184). Propositions 7.1.3(i) and 7.1.6, p. 167, supply the local real parts and the additive-constant ambiguity. Proposition 4.4.3(ii), pp. 107–108, states the nonresidue primitive formula; its proof is posed as an exercise in Exercise 4.4.1, p. 108. The exponential-removal implication applied on p. 185 is posed as an exercise in Exercise 5.2.21, p. 130.
