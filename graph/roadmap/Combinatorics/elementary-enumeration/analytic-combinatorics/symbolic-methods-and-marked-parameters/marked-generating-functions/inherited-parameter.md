# Inheritance of a parameter under unlabelled constructions

Let $\chi$ be a parameter vector on the output of an unlabelled construction. For a disjoint sum or Cartesian product, let the two input vectors $\xi$ and $\zeta$ take values in the same $\mathbb N^d$ as $\chi$. For a construction on one class, let its input vector $\xi$ take values in that $\mathbb N^d$. The output vector $\chi$ is inherited exactly when it obeys the rule for its construction:

- In a disjoint sum, the tag selects the input vector: $\chi(\operatorname{inl}x)=\xi(x)$ and $\chi(\operatorname{inr}y)=\zeta(y)$.
- In a Cartesian product, $\chi(x,y)=\xi(x)+\zeta(y)$ on ordered pairs, with coordinatewise addition.
- In a sequence, finite subset, multiset or nonempty cycle, $\chi$ is the coordinatewise sum of the vectors of its components, including each occurrence with its multiplicity. The empty sequence, subset and multiset have the zero vector; cycles are nonempty.

These are rules for the marks, separate from the corresponding rules for size.

## Depends on

- [Parameters on a combinatorial class](combinatorial-parameter.md)
- [Sequence construction for unlabelled classes](../ordinary-symbolic-method/sequence-construction.md)
- [Finite-subset construction for unlabelled classes](../ordinary-symbolic-method/powerset-construction.md)
- [Multiset construction for unlabelled classes](../ordinary-symbolic-method/multiset-construction.md)
- [Cycle construction for unlabelled classes](../ordinary-symbolic-method/cycle-construction.md)
- [Disjoint sum of combinatorial classes](../ordinary-symbolic-method/disjoint-sum.md)
- [Cartesian product of combinatorial classes](../ordinary-symbolic-method/cartesian-product.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.2.1, pp. 24–26 (constructions), and Definition III.5, p. 165 (inheritance)](https://ac.cs.princeton.edu/home/AC.pdf).
