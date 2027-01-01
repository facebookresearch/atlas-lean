# Algebraic tricategories

For each pair of objects $x,y$ of a tricategory $T$, the objects, arrows and two-cells of a bicategory $T(x,y)$ are the one-, two- and three-cells of $T$ with those outer endpoints. Composition and units are pseudofunctors

$$
T(y,z)\times T(x,y)\longrightarrow T(x,z),\qquad I_x:\mathbf{1}\longrightarrow T(x,x),
$$

where $\mathbf{1}$ is terminal. In particular, $I_x$ includes its action on the unique arrow and its comparison isomorphisms, not just a choice of object of $T(x,x)$.

Write $gf$ for the composite with $f$ first. The associator from $(hg)f$ to $h(gf)$ and the left and right unitors from the two unit-insertion composites to the identity are specified adjoint equivalences in the appropriate pseudofunctor bicategories. Four invertible modifications compare the pentagon paths and the three ways of placing a unit among two arrows. They obey the five-arrow associativity equation and the two unit equations.

## Depends on

- [Bicategory](../bicategories-and-two-cells.md)
- [Products of bicategories: definition](../../products-of-bicategories/statement.md)
- [Terminal bicategory](../../constructions-of-bicategories/the-terminal-bicategory-and-canonical-point-pseu/carrier.md)
- [Pseudofunctor](../pseudofunctors-transformations.md)
- [Adjunction in a bicategory](../bicategorical-prerequisites/adjunctions.md)
- [Adjoint equivalence in a bicategory](../bicategorical-prerequisites/adjoint-equivalences.md)
- [Strong transformation between pseudofunctors](../bicategorical-prerequisites/transformations/strong-between-pseudo.md)
- [Modifications of strong transformations between pseudofunctors](../bicategorical-prerequisites/transformations/modifications-pseudo-strong.md)
- [Bicategory of pseudofunctors and strong transformations](../bicategorical-prerequisites/transformations/pseudo-bicategory.md)

## Expansion

1. Construct the insertion pseudofunctors from the given weak units. Retain the inverse transformations, units, counits and triangle laws of the three adjoint equivalences.
2. Spell out the four modifications, including naturality, then the three pasting equations with all local associators, unitors and pseudofunctor constraints.
3. Treat the coopposite first on the cells and then on all the structure, transporting each equation without identifying the universes of different dimensions.

## References

- Nick Gurski, [*Coherence in Three-Dimensional Category Theory*](https://assets.cambridge.org/97811070/34891/excerpt/9781107034891_excerpt.pdf), Cambridge University Press, 2013, Introduction, pp. 2–3 and 7, on retaining adjoint equivalences.
- Nick Gurski, [*The monoidal structure of strictification*](https://tac.mta.ca/tac/volumes/28/1/28-01.pdf), *Theory and Applications of Categories* 28 (2013), 1–23, Definition 2.1, p. 6, for the one-object case.
- Peter Guthmann, [*The tricategory of formal composites and its strictification*](https://arxiv.org/pdf/1903.05777v1), Erlangen–Nürnberg master’s thesis manuscript, arXiv:1903.05777v1 (2019), Definition 3.1.1 and Notation 3.1.2, pp. 33–37, for the diagrams and unit convention.
