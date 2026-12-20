# Galois descent bound for the last minimum of a homomorphism lattice

Let $K_1/K$ be a finite Galois extension of fields of characteristic zero. Let $A$ and $B$ be
abelian varieties over $K$ with polarizations defined over $K$. For $F = K$ or $K_1$, let
$A_F$ and $B_F$ be their base changes to $F$ and write $\operatorname{Hom}_F(A,B)$ for the group
of homomorphisms $A_F \to B_F$ over $F$. Use the [Rosati metric](rosati-metric-on-homomorphism-lattices.md)
of the base-changed polarizations and the [last minimum](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/last-minimum.md)
$\Lambda$, with $\Lambda(0)=0$ for the zero lattice. Then

$$\Lambda\bigl(\operatorname{Hom}_K(A,B)\bigr) \le [K_1 : K]\,
\Lambda\bigl(\operatorname{Hom}_{K_1}(A,B)\bigr).$$

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties and homomorphisms
- [Base change](../abelian-schemes/abelian-schemes-and-relative-poincare-families/base-change.md)
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)
- [Rosati metric on lattices of homomorphisms](rosati-metric-on-homomorphism-lattices.md)
- [Last minimum](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/last-minimum.md), including the rank-zero convention

## Proof depends on

- [Galois descent of morphisms](../../schemes-and-morphisms/properties-of-morphisms/finite-fields-of-definition-of-morphisms/exists-unique-pullback-map-left-eq-of-fo.md), for the sums of Galois conjugates
- [Homomorphisms of abelian schemes and commutativity](../homomorphisms-of-abelian-schemes.md),
  for the homomorphism property of the descended maps
- [Four equivalent characterizations of finite Galois extensions](../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md), for the order of the Galois group
- [Dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for duality under field extension
- [Rosati metric on lattices of homomorphisms](rosati-metric-on-homomorphism-lattices.md), for the trace and the Rosati involution
- [The last minimum through spanning sets](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/last-minimum-eq-s-inf-span.md)

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108:
  Lemme 3.3 and its proof, pp. 2070–2071; §2, pp. 2062, 2064–2065 (field, homomorphisms and
  Rosati metric), and §3, p. 2069 (last minimum in positive rank).
