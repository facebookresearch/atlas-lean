# The Quillen plus construction

For a based connected CW complex $X$ and a perfect normal subgroup
$P\triangleleft\pi_1X$, so $[P,P]=P$, a plus construction is an acyclic map
$f:X\to X_P^+$ of based connected CW complexes with $\ker(\pi_1f)=P$.
It induces $\pi_1(X_P^+)\cong\pi_1(X)/P$. Acyclic means that the homotopy fiber
has zero reduced integral homology.

## Construction

Attach two-cells to kill $P$ and three-cells to correct the relative homology. The
result preserves homology with every local coefficient module on the quotient group.

## Depends on

- [CW complexes](../cw-complex.md)
- [Homotopy groups of based spaces](../higher-homotopy-groups/homotopy-group.md)
- [Normal subgroups](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Commutator subgroups](../../../../GroupTheory/commutators-and-engel-conditions/commutator-subgroup.md)
- [Quotient groups](../../../../GroupTheory/group-basics/quotient-group.md)
- [Homotopy fibers](../../../categorical-topology/compact-open-homotopy-pullbacks/homotopy-fiber.md)
- [Integral singular homology](../../homology-cohomology/hurewicz-theorem/integral-homology.md)
- [Local coefficient homology](../../homology-cohomology/homology-with-local-coefficients.md)

## Sources

- C. A. Weibel, The K-book: An introduction to algebraic K-theory, Graduate Studies in Mathematics 145, AMS, 2013 — [checked edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), IV Definitions 1.3, 1.4 and 1.4.1, Theorem 1.5 and Lemma 1.6; Exercise 1.4 for the cell construction.

## Expansion

1. Construct the two- and three-cell attaching maps and the relative integral/local-coefficient homology computation using perfectness.
2. Prove the acyclic-fiber/local-coefficient equivalence using the actual Serre spectral-sequence and universal-cover comparisons of Lemma 1.6.
3. Supply the existence and appropriate homotopy uniqueness/obstruction-theory route.

The definition specifies the map and its kernel; these cell and local-coefficient conclusions retain their proof supports.
