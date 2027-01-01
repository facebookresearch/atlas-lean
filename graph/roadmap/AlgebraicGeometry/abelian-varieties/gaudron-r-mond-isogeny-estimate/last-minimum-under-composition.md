# Submultiplicativity of last minima of homomorphism lattices

Let $K$ be a field of characteristic zero and let $A$, $B$ and $C$ be abelian varieties over $K$.
Fix a polarization over $K$ on each of them. For $X,Y$ among these varieties, let
$\Lambda(\operatorname{Hom}_K(X,Y))$ denote the [last minimum](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/last-minimum.md)
of the lattice of homomorphisms $X \to Y$ over $K$ for the
[Rosati metric](rosati-metric-on-homomorphism-lattices.md) of the chosen polarizations, with
$\Lambda(0)=0$ for the zero lattice.

Suppose that at least one of $A$ and $B$ is isogenous over $K$ to an abelian subvariety of $C$
defined over $K$. Then

$$\Lambda\bigl(\operatorname{Hom}_K(A,B)\bigr) \le
\Lambda\bigl(\operatorname{Hom}_K(A,C)\bigr)\,
\Lambda\bigl(\operatorname{Hom}_K(C,B)\bigr).$$

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties and homomorphisms
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)
- [Isogeny of abelian schemes](is-isogeny.md)
- [Quotient of an abelian variety by an abelian subvariety](../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md), for abelian subvarieties
- [Rosati metric on lattices of homomorphisms](rosati-metric-on-homomorphism-lattices.md)
- [Last minimum](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/last-minimum.md), including the rank-zero convention

## Proof depends on

- [Rosati norm of a composite](rosati-norm-of-a-composite.md)
- [Rosati metric on lattices of homomorphisms](rosati-metric-on-homomorphism-lattices.md), for the adjoints and the inner products
- [Abelian varieties are projective](../rigidity-line-bundles-and-duality/abelian-varieties-are-projective.md),
  for an ample line bundle over $K$ on $C$
- [Complement of an abelian subvariety](complete-reducibility/complement-of-an-abelian-subvariety.md),
  for a complement up to isogeny in $C$
- [Multiplication by n factors through an isogeny whose kernel it kills](complete-reducibility/multiplication-by-n-factors-through-an-isogeny.md), for inverses up to an integer multiple
- [The last minimum through spanning sets](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/last-minimum-eq-s-inf-span.md)

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108:
  Lemme 3.4 and its proof, p. 2071; §2, pp. 2062, 2064–2066 (field, isogenies, Rosati metric and
  Proposition 2.7), and §3, pp. 2069–2070 (last minimum in positive rank and choice of metric).
