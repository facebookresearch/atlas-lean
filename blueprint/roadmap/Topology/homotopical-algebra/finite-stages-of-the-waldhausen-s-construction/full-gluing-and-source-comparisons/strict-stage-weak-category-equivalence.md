# Strict and IsZero weak-equivalence subcategories agree

Let $\mathcal C$ be a small category with cofibrations and weak equivalences containing isomorphisms and closed under composition. Write $wS_n^{\mathrm{str}}(\mathcal C)$ and $wS_n^z(\mathcal C)$ for the categories with all the corresponding stage objects and only their objectwise weak-equivalence natural transformations. The strict-stage inclusion

$$wS_n^{\mathrm{str}}(\mathcal C)\longrightarrow wS_n^z(\mathcal C)$$

is an equivalence of ordinary categories.

## Proof sketch

The inclusion is fully faithful on the restricted morphisms because the objectwise weak-equivalence test is the same on both sides. Strict normalization provides a representative of every object. Its natural-isomorphism components are weak equivalences, so it also provides essential surjectivity in the restricted category. Conjugation by the normalization isomorphisms preserves objectwise weak equivalences using only isomorphisms and composition; it defines the restricted quasi-inverse. Full gluing is unnecessary for this equivalence.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)

## Proof depends on

- [IsZero stage diagonals can be normalized to chosen zero](strict-diagonal-normalization.md)
- [Strict-zero stages and IsZero stages have equivalent categories](strict-stage-inclusion-equivalence.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Weq 1 and inherited weak-equivalence categories, §1.2, pp. 326–327; source stage convention, §1.3, p. 328](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [IV Definition 8.3; IV Example 3.2.1](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
