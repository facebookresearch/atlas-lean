# Barr–Beck–Lurie monadicity

Let G:D → C be a right adjoint between infinity-categories. Then G is monadic if and
only if it is conservative and D admits geometric realizations of G-split simplicial
objects and G preserves those realizations. The split data include the coherent extra
degeneracies in C.

## Proof sketch

The source constructs a left adjoint to the comparison by realizing each coherent
free-algebra bar resolution. Preservation of the G-split realizations makes the unit an
equivalence; conservativity gives the counit. Conversely, the monadic forgetful functor
creates its split simplicial colimits and reflects equivalences.

## Depends on

- [Comparison functor of an adjunction](monadic-comparison-functor.md)
- [Split simplicial objects relative to a right adjoint](../functors-and-equivalences/functors-and-adjunctions/g-split-simplicial-object.md)
- [Geometric realization of a simplicial object](../functors-and-equivalences/functors-and-adjunctions/simplicial-geometric-realization.md)

## Proof depends on

- [A split augmented simplicial object is an absolute colimit](../limits-and-kan-extensions/split-augmented-simplicial-colimit.md)

## Sources

- Emily Riehl and Dominic Verity, Homotopy coherent adjunctions and the formal theory of monads, Advances in Mathematics 286 (2016), 802–888, DOI 10.1016/j.aim.2015.09.011 — [checked edition](https://emilyriehl.github.io/files/adjunctions.pdf), Theorems 7.2.4 and 7.2.7, Proposition 6.3.7.
- Jacob Lurie, Higher Algebra, author manuscript of 18 September 2017 — [checked edition](https://www.math.ias.edu/~lurie/papers/HA.pdf), Theorem 4.7.3.5.
