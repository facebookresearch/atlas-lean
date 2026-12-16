# Filtered complexes

An increasing filtration of a chain complex $C_\bullet$ is a nested family of subcomplexes $F_pC_\bullet$. The requirement $d(F_pC_n)\subseteq F_pC_{n-1}$ makes each quotient $F_pC_\bullet/F_{p-1}C_\bullet$ a chain complex.

The quotients make up the associated graded complex. With filtration degree $p$ and total degree $p+q$, the homological spectral sequence starts with

$$
E^0_{p,q} = (F_p C_{p+q})/(F_{p-1} C_{p+q}),
\qquad
E^1_{p,q}=H_{p+q}(F_p C_\bullet/F_{p-1} C_\bullet).
$$

A class on the first page has a representative in $F_pC_{p+q}$ whose boundary lies in $F_{p-1}C_{p+q-1}$. The next differential detects that boundary one level down. If the representative can be adjusted so that its boundary lies still lower, later pages detect the remaining obstruction. This is how the filtration records more than the homology of its individual quotients.

## Example

A filtration of a space by subspaces $X_p$ gives the filtration
$F_pC=C_\bullet(X_p;R)$ of its [singular chain complex](../../../Topology/algebraic-topology/homology-cohomology/singular-homology-theory/singular-chain-complex-functor.md).
Its quotients are the [relative chain complexes](../../../Topology/algebraic-topology/homology-cohomology/singular-homology-theory/singular-homology/relative-homology.md)
of successive subspaces.

## Expansion

Statement prerequisites:

- [Spectral sequence pages and indexing](pages-and-indexing.md): the page shape tracks the filtration and total degrees in the associated graded complex.

## Sources

- Charles A. Weibel, [*An Introduction to Homological Algebra*](https://doi.org/10.1017/CBO9781139644136.006), Chapter 5, “Spectral Sequences.”
- The Stacks Project, [Section 12.24, “Spectral sequences: filtered complexes”](https://stacks.math.columbia.edu/tag/012K), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`, Definition 12.24.1 and Lemma 12.24.2, with the cochain indexing reversed.
