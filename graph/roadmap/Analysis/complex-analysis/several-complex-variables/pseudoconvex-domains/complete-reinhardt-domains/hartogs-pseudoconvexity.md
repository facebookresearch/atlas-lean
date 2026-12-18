# Hartogs pseudoconvexity by a continuous exhaustion

A domain $U\subseteq\mathbb C^n$ is **Hartogs pseudoconvex** if it admits a continuous function $u:U\to\mathbb R$ with both properties below.

- It is plurisubharmonic: on the open set of complex $\zeta$ for which $a+b\zeta\in U$, the restriction $\zeta\mapsto u(a+b\zeta)$ is subharmonic for every $a,b\in\mathbb C^n$. For this continuous real-valued restriction, the submean inequality is tested on discs whose closure lies in that open set.
- It is an exhaustion: for every real $r$, the closure in $\mathbb C^n$ of $\{z\in U:u(z)<r\}$ is compact and is contained in $U$.

## Depends on

- [Is Plurisubharmonic](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/hermitian-line-bundles-on-arithmetic-models/hermitian-local-chern-models/is-plurisubharmonic.md): the continuous, finite-valued complex-line submean predicate in arbitrary dimension applies to this exhaustion.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): the exhaustion is finite valued and continuous.
- [Compact space](../../../../../Topology/topological-spaces/compact-space.md): compactness of the closures of sublevel sets.
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): closure in the ambient space.
- [Is Continuous Subharmonic On](../../../../potential-theory/subharmonic-functions/is-continuous-subharmonic-on.md): test continuous restrictions on discs compactly contained in the slice.

## Related topics

- [Pseudoconvex domains](../is-pseudoconvex-domain.md): the existing page defines pseudoconvexity by compact holomorphic hulls rather than by an exhaustion.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), version 4.5 (December 9, 2026), §2.4, Proposition 2.4.3(ii), p. 81, states the submean equivalence; completing its proof is posed as an exercise in Exercise 2.4.8. Definition 2.4.8, pp. 83–84, supplies the line test. For the continuous real-valued exhaustion and relatively compact strict sublevels, see §2.5, Definition 2.5.3, p. 92, and p. 90.
