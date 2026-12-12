# Inheritance of a parameter under labelled constructions

Fix $d\ge1$ and label-compatible input parameters with values in $\mathbb N^d$. A label-compatible output parameter is **inherited** if it obeys the rule for its construction:

- For a disjoint sum, use the parameter of the summand indicated by the tag.
- For a labelled product, add the parameter vectors of the two reduced factors.
- For a labelled sequence, set or cycle of positive-size components, add the parameter vectors of the reduced components. The empty sequence and set have parameter zero; for a nonempty cycle the choice of rotation does not affect the sum.

## Depends on

- [Compatibility of a parameter with labels](label-compatible-parameter.md)
- [Disjoint sum of combinatorial classes](../ordinary-symbolic-method/disjoint-sum.md)
- [Labelled product of two classes](../labelled-symbolic-method/labelled-product.md)
- [Order-preserving reduction of labels](../labelled-symbolic-method/label-reduction.md)
- [Sequence construction on a labelled class](../labelled-symbolic-method/labelled-sequence-construction.md)
- [Set construction on a labelled class](../labelled-symbolic-method/labelled-set-construction.md)
- [Cycle construction on a labelled class](../labelled-symbolic-method/labelled-cycle-construction.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.4, inheritance following Eq. (28), p. 174](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Definition III.5 (the construction rules before the labelled adaptation), p. 165](https://ac.cs.princeton.edu/home/AC.pdf).
