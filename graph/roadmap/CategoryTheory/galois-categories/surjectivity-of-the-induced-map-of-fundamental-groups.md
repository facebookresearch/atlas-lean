# Surjectivity of the induced map of fundamental groups

Let $\mathcal{C}$ and $\mathcal{C}'$ be Galois categories with fibre functors
$F' \colon \mathcal{C}' \to \mathrm{FinSet}$ and $F = F' \circ H \colon \mathcal{C} \to \mathrm{FinSet}$,
where $H \colon \mathcal{C} \to \mathcal{C}'$ is an exact functor, and let
$u \colon \operatorname{Aut}(F') \to \operatorname{Aut}(F)$ be the continuous homomorphism that
restricts an automorphism of $F'$ along $H$. The following are equivalent:

1. $u$ is surjective;
2. $H(X)$ is connected for every connected object $X$ of $\mathcal{C}$;
3. $H$ is fully faithful.

## Remarks

Mathlib has related but different declarations: `CategoryTheory.PreGaloisCategory.PreservesIsConnected`,
the property of a functor that it sends connected objects to connected objects, and
`CategoryTheory.PreGaloisCategory.autMap_surjective_of_isGalois`, the surjectivity of the map of
automorphism groups induced by a morphism of Galois objects; neither states the equivalence above.

## Depends on

- [A Galois category is equivalent to finite continuous Aut(F)-sets](../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/galois-category-of-finite-etale-coverings/galois-category-equivalence.md),
  for Galois categories, fibre functors and the topology of $\operatorname{Aut}(F)$

## Sources

- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé V, §6, the pointed objects and the remarks that precede Proposition 6.4, from which it and
  the results after it are derived, pp. 112–113, and Proposition 6.9, p. 113.
