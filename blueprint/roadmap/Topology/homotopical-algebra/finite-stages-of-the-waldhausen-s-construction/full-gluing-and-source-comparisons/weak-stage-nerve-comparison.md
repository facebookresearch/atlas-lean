# Strict and IsZero S-stage nerves are levelwise equivalent

For a small full Waldhausen category $\mathcal C$, take ordinary nerve in the objectwise weak-equivalence direction. The strict-stage inclusions give a map of bisimplicial sets

$$NwS_\bullet^{\mathrm{str}}(\mathcal C)\longrightarrow NwS_\bullet^z(\mathcal C).$$

At each fixed stage degree $n$, the map of nerves is a simplicial homotopy equivalence. The comparison sends the constant-zero stage to the constant-zero stage.

## Proof sketch

The weak-category equivalence supplies a quasi-inverse in degree $n$ and its unit and counit natural isomorphisms. Applying ordinary nerve gives the two maps; the nerve homotopies of those natural isomorphisms give their inverse-composite homotopies. Use the inverse natural isomorphism if the chosen homotopy convention requires the reverse direction. Strict-inclusion compatibility supplies the bisimplicial map. The inclusion fixes the zero stage. A normalization inverse is needed degreewise for the homotopies, not as a strictly simplicial inverse.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Gluing](../../../../CategoryTheory/not-yet-classified/waldhausen-gluing-axiom.md)
- [Nerve of a category](../../../simplicial-homotopy-theory/nerve-of-category.md)

## Proof depends on

- [Strict and IsZero weak-equivalence subcategories agree](strict-stage-weak-category-equivalence.md)
- [Strict-stage inclusions commute with restriction](strict-inclusion-simplicial-compatibility.md)
- [Nerve Homotopy](../../../simplicial-homotopy-theory/nerve-homotopies/nerve-homotopy.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Ordinary nerves of wS_n and simplicial realization convention, §1.3, pp. 328–329](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [IV Homotopy-theoretic Properties 3.2 and Example 3.2.1](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
- Atlas-Lean, public source at 33c2b3aa1045750e2982e2df076bc9cdf7923476 — [CategoryTheory.NatTrans.nerveHomotopy, lines 371–396](https://github.com/facebookresearch/atlas-lean/blob/33c2b3aa1045750e2982e2df076bc9cdf7923476/MathlibExt/CategoryTheory/NerveHomotopy.lean).
