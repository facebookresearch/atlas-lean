# Spreading generic cobordism dimension relations

In the generic stalk over an integral characteristic-zero k-model of F, every dimension relation in the F-decorated cobordism quotient becomes zero after spreading to a sufficiently small open model. The bound is the relative F-dimension, not the larger absolute k-dimension of the model.

## Proof sketch

Spread the smooth map and all line bundles to finite-presentation data over a smooth open model. Express every base line bundle as a difference of very ample bundles. The FGL expansion is finite on a given decorated cycle by absolute nilpotence, and each resulting monomial contains at least the original number of first-Chern factors. If that number exceeds dim_F T, choose the finitely many very ample sections in general position over F; their simultaneous zero schemes are empty. Spread those sections and their smooth partial intersections. Shrinking the model makes their common zero schemes empty, since their finite-type images are constructible and miss the generic point. Successive section relations kill the terms. The same argument kills extra high-degree terms introduced by changing an FGL truncation bound.

## Depends on

- [The geometric cobordism cycle quotient](../universal-cobordism/algebraic-cobordism-cycle-quotient.md)

## Sources

- Levine–Morel, [*Algebraic Cobordism*](https://doi.org/10.1007/3-540-36824-8), Springer Monographs in Mathematics (2007), Lemma 4.4.2, pp. 123–124, for spreading cycles and relations. Definition 2.4.1, p. 36, and Lemmas 2.4.2 and 2.4.4, p. 37, give the dimension quotient and nilpotence; Definition 2.4.5 and Lemma 2.4.7, p. 37, give the section relations; Definition 2.4.10 and Remark 2.4.11, pp. 38–39, give the formal group law quotient. The argument above spells out the relative-dimension step.
