# Contracting an acyclic rational cochain complex

Every acyclic rational cochain complex $K$, indexed by all integers, admits a rational linear map $h$ of degree $-1$ satisfying $dh+hd=\mathrm{id}$. The same statement applies to a nonnegative complex extended by zero in negative degrees.

## Proof sketch

In each degree choose a complement $L^n$ to the cocycle subspace $Z^n$ using the existing division-ring complement theorem. Acyclicity makes $d:L^n\to Z^{n+1}$ an isomorphism: its kernel is $L^n\cap Z^n$, and its image is the whole boundary subspace $Z^{n+1}$. On $Z^n\oplus L^n$, define $h$ by the inverse of $d:L^{n-1}\to Z^n$ on the first summand and zero on the second. On these two summands $dh$ and $hd$ give the corresponding projections, proving their sum is the identity.

## Depends on

- [Cochain complexes](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)

## Proof depends on

- [Every subspace over a division ring has a complement](../../../../../../LinearAlgebra/bases-and-dimension/subspace-complement.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Theorem 2.2 proof p282, linear decomposition of a generator complex; §1 p277, contracting-homotopy equation.
