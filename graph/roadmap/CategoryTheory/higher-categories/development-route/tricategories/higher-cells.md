# Tritransformations, trimodifications and perturbations

For any two trihomomorphisms $F,G:S→T$ between tricategories, form the bicategory of transformations from $F$ to $G$. A tritransformation $α$ has one-cells $α_x:Fx→Gx$ for the objects $x$ of $S$. For each $x,y$ it has an adjoint equivalence between pseudofunctors from $S(x,y)$ to $T(Fx,Gy)$, with components

$$
α_y F(f)\longrightarrow G(f)α_x\qquad (f:x→y),
$$

and invertible modifications for composition and units. These tritransformations are the objects of the bicategory. Its arrows are trimodifications, with two-cell components, and the arrows between these are perturbations, with three-cell components.

## Depends on

- [Algebraic tricategories](algebraic-tricategories.md)
- [Trihomomorphisms with weak unit comparisons](trihomomorphisms.md)
- [Bicategory](../bicategories-and-two-cells.md)
- [Adjoint equivalence in a bicategory](../bicategorical-prerequisites/adjoint-equivalences.md)
- [Bicategory of pseudofunctors and strong transformations](../bicategorical-prerequisites/transformations/pseudo-bicategory.md)
- [Strong transformation between pseudofunctors](../bicategorical-prerequisites/transformations/strong-between-pseudo.md)
- [Modifications of strong transformations between pseudofunctors](../bicategorical-prerequisites/transformations/modifications-pseudo-strong.md)

## Expansion

1. Give the transformation adjoint equivalences, associativity condition and both unit conditions, then the two compatibilities of a trimodification and the square for a perturbation.
2. Construct the category of trimodifications and perturbations for each pair of transformations, then both whiskerings, associator and unitors of the bicategory.
3. Separate the local strictness question, where only the hom-bicategories of the target are strict, from the Gray structure on a whole functor object.

## References

- Nick Gurski, [*Coherence in Three-Dimensional Category Theory*](https://assets.cambridge.org/97811070/34891/excerpt/9781107034891_excerpt.pdf), Cambridge University Press, 2013, Introduction, pp. 7–8, on higher cells and their composites.
- Nick Gurski, [*Biequivalences in tricategories*](https://tac.mta.ca/tac/volumes/26/14/26-14.pdf), *Theory and Applications of Categories* 26 (2012), 349–384, §4, pp. 367–369, for the levels of cells and the component construction with Gray target.
