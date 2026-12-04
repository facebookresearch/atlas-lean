# Ordering minimal generators by degree

A finite-type nilpotent minimal Sullivan algebra has a homogeneous generator ordering that is nondecreasing in degree and in which each differential uses only earlier generators. It may be obtained by sorting the existing Sullivan generator ordering by degree and retaining its ordering within each degree.

## Proof sketch

In $d(v)$ for a degree $n$ generator, every monomial has degree $n+1$ and at least two positive-degree factors. Each factor consequently has degree at most $n$. Generators of smaller degree become earlier under the new ordering; a factor of degree $n$ was already earlier and retains that within-degree order. Thus the differential condition survives sorting. The ordered extension structure supplies a homogeneous basis; each degree has a finite basis by finite type. This gives the required generator ordering.

## Depends on

- [Minimal Sullivan algebras](../../minimal-sullivan-algebra.md)

## Proof depends on

- [Ordered Sullivan extension structures](../cohomology-and-induction/sullivan-extension-sequence.md)
- [Every vector space has a basis](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §2 minimality pp278–281 and refined nilpotent stages p281; generator-degree count used in the source comparison.
