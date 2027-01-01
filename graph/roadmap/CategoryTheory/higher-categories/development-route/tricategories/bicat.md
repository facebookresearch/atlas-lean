# The tricategory of bicategories

In $\mathrm{Bicat}$ the objects are bicategories. For $A,B$ its hom-bicategory consists of pseudofunctors $A→B$, strong transformations and modifications. For pseudofunctors $F,F':A→B$ and $G,G':B→C$ and transformations $α:F⇒F'$ and $β:G⇒G'$, take the horizontal composite to be

$$
GF\xrightarrow{Gα} GF'\xrightarrow{βF'} G'F'.
$$

The comparison with the path through $G'F$ is an invertible modification, with components supplied by pseudonaturality of $β$ at the components of $α$.

## Depends on

- [Algebraic tricategories](algebraic-tricategories.md)
- [Bicategory](../bicategories-and-two-cells.md)
- [Pseudofunctor](../pseudofunctors-transformations.md)
- [Bicategory of pseudofunctors and strong transformations](../bicategorical-prerequisites/transformations/pseudo-bicategory.md)
- [Strong transformation between pseudofunctors](../bicategorical-prerequisites/transformations/strong-between-pseudo.md)
- [Modifications of strong transformations between pseudofunctors](../bicategorical-prerequisites/transformations/modifications-pseudo-strong.md)

## Expansion

1. Construct the composition pseudofunctors, units, associators and unitors with all modifications and axioms, allowing distinct universes for objects, arrows and two-cells.
2. Compare with the other whiskering order using the displayed boundaries. Keep the subsequent comparison via string strictification separate from this construction.

## References

- Stephen Lack, [*Bicat is not triequivalent to Gray*](https://tac.mta.ca/tac/volumes/18/1/18-01.pdf), *Theory and Applications of Categories* 18 (2007), 1–3, §1, p. 1.
- Antonio M. Cegarra and Benjamín A. Heredia, [*Geometric Realizations of Tricategories*](https://arxiv.org/pdf/1203.3664v2), *Algebraic & Geometric Topology* 14 (2014), 1997–2064, arXiv:1203.3664v2, p. 7, (1), for the order of composition and the comparison.
