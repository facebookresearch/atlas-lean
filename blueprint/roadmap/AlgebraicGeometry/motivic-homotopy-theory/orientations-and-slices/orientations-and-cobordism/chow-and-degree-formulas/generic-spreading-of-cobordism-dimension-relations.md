# Spreading generic cobordism dimension relations

In the generic stalk over an integral characteristic-zero k-model of F, every dimension relation in the F-decorated cobordism quotient becomes zero after spreading to a sufficiently small open model. The bound is the relative F-dimension, not the larger absolute k-dimension of the model.

## Proof sketch

Spread the smooth map and all line bundles to finite-presentation data over a smooth open model. Express every base line bundle as a difference of very ample bundles. The FGL expansion is finite on a given decorated cycle by absolute nilpotence, and each resulting monomial contains at least the original number of first-Chern factors. If that number exceeds dim_F T, choose the finitely many very ample sections in general position over F; their simultaneous zero schemes are empty. Spread those sections and their smooth partial intersections. Shrinking the model makes their common zero schemes empty, since their finite-type images are constructible and miss the generic point. Successive section relations kill the terms. The same argument kills extra high-degree terms introduced by changing an FGL truncation bound.

## Depends on

- [The geometric cobordism cycle quotient](../universal-cobordism/algebraic-cobordism-cycle-quotient.md)

## Sources

- Levine–Morel, Algebraic Cobordism, Springer Monographs in Mathematics (2007) — [source edition](https://doi.org/10.1007/3-540-36824-8), Lemma4.4.2, original relation-spreading argument, author printed pp.99–100; Definitions2.4.1/2.4.10, dimension and section relations; the relative-dimension expansion is made explicit here.
