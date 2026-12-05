# Lifting against DG cells detects projective fibrations

For a right DG module map p:N→M, p has the right lifting property against J_T exactly when every p(x)^n is surjective. It has the right lifting property against I_T exactly when it is degreewise surjective and an objectwise quasi-isomorphism.

## Proof sketch

Free/evaluation adjunction reduces to cochains. A disk map is an arbitrary element, giving the J criterion. For I, a square asks for a lift u with prescribed differential v and prescribed image p(u). A surjective quasi-isomorphism has acyclic kernel, so correcting any lift by a kernel primitive solves it. Conversely I-lifting first lifts cycles, then arbitrary elements by lifting their differentials; the same prescribed-boundary lifting proves injectivity on cohomology.

## Depends on

- [Generating cells of the projective DG-module model](projective-dg-module-cells.md)
- [Is Module Trivial Fibration](../../../not-yet-classified/dgquasi-functor-models/is-module-trivial-fibration.md)

## Proof depends on

- [Free DG modules and evaluation](free-dg-module-evaluation.md)

## Sources

- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid 2006, Volume II, 151–190; locators in the [author copy dated 26 February 2006](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), §3.2, p. 6, cofibrancy definition and Theorem 3.2.
- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae 167 (2007), 615–667, DOI 10.1007/s00222-006-0025-y; locators in the [arXiv:math/0408337v7 edition, 19 October 2006](https://arxiv.org/pdf/math/0408337v7), Definition 3.1, p. 12, objectwise quasi-isomorphism/epimorphism projective fibrations.
