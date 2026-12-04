# Rowwise homotopy equivalences induce a bisimplicial realization equivalence

Let $f:X\to Y$ be a map of bisimplicial sets, that is, functors $(\Delta\times\Delta)^{\mathrm{op}}\to\mathrm{Set}$ in a fixed universe. Suppose that for every $p\ge0$ the row realization $|X_{p,\bullet}|\to|Y_{p,\bullet}|$ is a homotopy equivalence. Then the induced map on double geometric realizations $BX\to BY$ is a homotopy equivalence. Equivalently, $|\operatorname{diag}X|\to|\operatorname{diag}Y|$ is a homotopy equivalence, under the canonical diagonal/double-realization homeomorphisms. In particular this holds when every row map is a simplicial homotopy equivalence.

## Proof sketch

Realize first in the row direction. The horizontal degeneracy maps identify their images with simplicial subsets, and the union of these degenerate images is a simplicial subset as well. Its realization is a CW subcomplex, so the latching inclusion is a cofibration. The skeletal realization argument therefore preserves rowwise homotopy equivalences: at each finite stage glue along these cofibrations, and use the CW weak topology to pass through the skeletal union. This is the bisimplicial realization theorem of Weibel IV.3.6.1(i). The canonical diagonal/double-realization homeomorphism recorded in IV.3.6 gives the diagonal comparison. A simplicial row homotopy realizes to an ordinary homotopy, giving the last assertion.

## Depends on

- [Simplicial set](../../../simplicial-homotopy-theory/simplicial-set.md)
- [Geometric realization of a simplicial set](../../../simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/geometric-realization.md)

## Proof depends on

- [CW complexes](../../../algebraic-topology/homotopy-theory/cw-complex.md)

## Sources

- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [IV Definition 3.6, its diagonal/double-realization comparison, and Theorem 3.6.1(i)](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
