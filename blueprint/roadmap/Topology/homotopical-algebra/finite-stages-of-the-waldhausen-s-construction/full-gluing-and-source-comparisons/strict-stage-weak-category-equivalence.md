# Chosen-zero and zero-object diagonal weak stage categories are equivalent

Let $\mathcal C$ be a small category with cofibrations and a chosen zero
object, and with weak equivalences containing isomorphisms and closed under
composition. Then the inclusion
$wS_n^{\mathrm{str}}(\mathcal C)\to wS_n^z(\mathcal C)$ is an equivalence of
categories.

## Proof sketch

On the common objects the weak morphisms agree, giving full faithfulness.
The normalization $NA$ of each $A$ is connected to it by the diagram
isomorphism $\varepsilon_A$, which is invertible in the weak stage category
since both it and its inverse are objectwise isomorphisms. This proves
essential surjectivity. The quasi-inverse on maps is conjugation by these
isomorphisms, which preserves weak equivalences by composition.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Cofibrations and weak equivalences of S-stages](s-stage-cofibrations-and-weak-equivalences.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)

## Proof depends on

- [Zero-object diagonals can be normalized to the chosen zero](strict-diagonal-normalization.md)

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, LNM 1126, Springer (1985), 318–419 — [Weq 1, p. 326, and §1.3, pp. 328–329, chosen-zero stages and objectwise weak equivalences](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, *The K-book*, GSM 145, AMS (2013) — [II Definition 9.1.1, weak equivalences as a subcategory](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
- T. Leinster, *Basic Category Theory*, Cambridge University Press (2014) — [Proposition 1.3.18, full faithfulness and essential surjectivity criterion for equivalence](https://doi.org/10.1017/CBO9781107360068).
