# The weight laws of the power-approximation monad

The splitting T=⊕_{m≥0}T_m satisfies: the ring unit lands in T0; the monad unit lands in T1; algebra multiplication maps T_a⊗T_b to T_(a+b); monad multiplication maps T_aT_b to T_(ab).

## Proof sketch

Each finite symmetric-power operation counts tensor labels. Multiplication concatenates two sets of labels, adding their sizes; substitution replaces each of a labels by a block of b, multiplying sizes. The empty label set and singleton give the two units. The spectral formulas induce the same weight factoring on the finite-free presentations, and Kan extension retains them.

## Depends on

- [The monad structure on algebraic power approximation](algebraic-approximation-monad-structure.md)
- [The monoidal coherence of algebraic approximation](approximation-monoidal-coherence.md)

## Proof depends on

- [Completed extended powers of Morava E-modules](../e-modules-and-completion/completed-e-extended-power.md)
- [The weight functor is the Kan extension of its finite-free restriction](weight-approximation-finite-free-density.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), §4.11, p. 348 (arXiv v2 §4.24).
