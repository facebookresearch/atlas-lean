# Simplex reindexing is Waldhausen exact

Let $\mathcal C$ be a small full Waldhausen category with a chosen zero object. For every order-preserving map $\alpha:[m]\to[n]$, interval precomposition

$$\alpha^*:S_n(\mathcal C)\longrightarrow S_m(\mathcal C),\qquad (\alpha^*A)_{ij}=A_{\alpha(i),\alpha(j)},$$

is exact: it preserves the zero stage, relative cofibrations, objectwise weak equivalences and pushouts along relative cofibrations. Here $S_n$ denotes either the chosen-zero or the zero-object diagonal stage category, equipped with its relative cofibrations and objectwise weak equivalences. Restriction preserves the chosen constant-zero stage strictly.

## Proof sketch

Every non-strict triple in $[m]$ maps to a non-strict triple in $[n]$, so restriction preserves stage membership, including collapsed intervals. Subquotient cofibration transfer supplies the relative condition for every triple of the new zero row, even when $\alpha(0)>0$. Restriction takes a pointwise stage pushout to a pointwise pushout in the smaller interval diagram category. Objectwise weak equivalences remain objectwise under restriction, and the constant-zero stage restricts to itself. For zero-object diagonal stages, restrict the natural isomorphism from a chosen-zero normalization and transport the relative maps along it. This also proves the usual quotient initial face, omission faces and duplication degeneracies are exact.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [The full Waldhausen gluing axiom](../../../../CategoryTheory/not-yet-classified/waldhausen-gluing-axiom.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Cofibrations and weak equivalences of S-stages](s-stage-cofibrations-and-weak-equivalences.md)
- [Simplicial Waldhausen categories and exact functors](simplicial-waldhausen-categories.md)

## Proof depends on

- [S-stages carry the full Waldhausen structure](s-stage-full-waldhausen-structure.md)
- [IsZero stage diagonals can be normalized to chosen zero](strict-diagonal-normalization.md)
- [Relative cofibrations induce cofibrations on subquotients](subquotient-cofibration-transfer.md)
- [Subquotient functors preserve relative stage pushouts](subquotient-pushout-comparison.md)
- [Strict normalization respects relative cofibrations](normalization-cofibration-compatibility.md)
- [Relative S-stage cofibrations admit stage pushouts](relative-stage-pushout.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Exact subquotient functors, Proposition 1.1.4, p. 324; faces and degeneracies, §1.3, pp. 328–329](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [IV Definition 8.3.1; Exercises IV.8.1–8.2](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
