# A power-series convergence domain is complete Reinhardt

Suppose the complex power series $\sum_{\alpha\in\mathbb N_0^n}c_\alpha z^\alpha$ converges absolutely on a neighborhood of the origin. The interior of its absolute-convergence set is a complete Reinhardt domain in $\mathbb C^n$.

## Depends on

- [Domain of convergence of a power series at the origin](domain-of-convergence.md)
- [Complete Reinhardt domain](complete-reinhardt-domain.md)
- [Interior of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md): openness and membership of zero in the interior under the neighborhood hypothesis.

## Proof depends on

- [Mono](../../rings-of-convergent-power-series/mono.md): summability of the absolute terms is preserved under coordinatewise decrease of the nonnegative radii, including a decrease to zero.
- [A map into a product space is continuous iff each coordinate function is continuous](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md): continuity of coordinate maps formed from the modulus, addition of a constant and multiplication by a fixed unit complex number.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): an open preimage gives the neighborhood needed for the passage from absolute convergence to its interior, including at points with zero coordinates.
- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the radial path $t\mapsto tz$ from zero to $z$, with $0\le t\le 1$.
- A set that contains a path from a fixed point of the set to every other point is connected.

## Sources

- Jiří Lebl, *Tasty Bits of Several Complex Variables*, version 4.5 (9 December 2026), §1.2, [pp. 18–19](https://www.jirka.org/scv/scv.pdf#page=18) for monomials and absolute convergence, [p. 23 after Proposition 1.2.3](https://www.jirka.org/scv/scv.pdf#page=23) for the interior convention, and [Example 1.2.4, p. 24](https://www.jirka.org/scv/scv.pdf#page=24) for a nonopen absolute-convergence set.
- Same edition, §1.2, [Proposition 1.2.6 and Exercise 1.2.9, p. 25](https://www.jirka.org/scv/scv.pdf#page=25) for the theorem and the exercise asking for its proof. See also §2.6, [p. 102 before Exercise 2.6.17](https://www.jirka.org/scv/scv.pdf#page=102) for the closed-polydisc convention in the definition of completeness.
