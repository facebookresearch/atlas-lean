# Gray tensor product and the universal cubical functor

Let $A,B,C$ be strict two-categories. Write $\mathrm{2Cat}(A,B)$ for the set of strict two-functors and $\mathrm{Ps}(B,C)$ for the two-category of strict two-functors, pseudonatural transformations and modifications. There is a two-category $A\otimes B$ with a cubical functor $R:A\times B→A\otimes B$ giving bijections natural in $C$:

$$
\mathrm{2Cat}(A,\mathrm{Ps}(B,C))\cong
\mathrm{2Cat}(A\otimes B,C)\cong
\mathrm{Cub}(A\times B,C).
$$

The right-hand set consists of cubical functors; the map to it is precomposition with $R$. The tensor is the product of a symmetric monoidal closed structure on strict two-categories and strict two-functors.

## Depends on

- [Strict bicategory](../bicategorical-prerequisites/strict-bicategories.md)
- [Strict pseudofunctors: definition](../../strict-pseudofunctors/statement.md)
- [Strong transformation between pseudofunctors](../bicategorical-prerequisites/transformations/strong-between-pseudo.md)
- [Modifications of strong transformations between pseudofunctors](../bicategorical-prerequisites/transformations/modifications-pseudo-strong.md)
- [Cubical functors of two variables](cubical-functors.md)

## Expansion

1. Build the internal hom and the representing object with its evaluation and currying maps. Include the terminal two-category as unit and the monoidal constraints.
2. Construct the universal cubical functor and prove uniqueness of each strict extension. Track the order of the two variables when comparing cubical and opcubical conventions.

## References

- John Bourke and Nick Gurski, [*The Gray tensor product via factorisation*](https://arxiv.org/pdf/1508.07789v2), *Applied Categorical Structures* 25 (2017), 603–624, arXiv:1508.07789v2, Definitions 2.6–2.8, Proposition 2.10, Proposition 3.9 and the construction following it, Theorem 3.16.
- Nick Gurski, [*The monoidal structure of strictification*](https://tac.mta.ca/tac/volumes/28/1/28-01.pdf), *Theory and Applications of Categories* 28 (2013), 1–23, §1, pp. 4–5, especially Theorem 1.6.
