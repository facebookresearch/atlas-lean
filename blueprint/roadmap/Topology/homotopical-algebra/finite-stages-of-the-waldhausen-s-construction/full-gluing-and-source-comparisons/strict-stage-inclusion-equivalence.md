# Chosen-zero and zero-object diagonal stage categories are equivalent

For a small category $\mathcal C$ with cofibrations and a chosen zero object,
the inclusion $I_n:S_n^{\mathrm{str}}(\mathcal C)\to S_n^z(\mathcal C)$ is
fully faithful and essentially surjective, hence an equivalence of categories.

## Proof sketch

Both are full subcategories of the same interval diagram category, giving
full faithfulness. For each $A$ in $S_n^z(\mathcal C)$, replace its diagonal
entries by $0$ and conjugate the diagram maps by the component isomorphisms.
The resulting diagram $NA$ is an object of $S_n^{\mathrm{str}}(\mathcal C)$
and $I_nNA\cong A$, giving essential surjectivity.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)

## Proof depends on

- [Zero-object diagonals can be normalized to the chosen zero](strict-diagonal-normalization.md)

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, LNM 1126, Springer (1985), 318–419 — [Cof 1 and Cof 3, p. 320; §1.3, p. 328, chosen-zero stages and their cofiber squares](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, *The K-book*, GSM 145, AMS (2013) — [II Definition 9.1, cofibrations and the pushout definition of cofiber; IV Definition 8.3, chosen-zero convention](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
- T. Leinster, *Basic Category Theory*, Cambridge University Press (2014) — [Proposition 1.3.18, full faithfulness and essential surjectivity criterion for equivalence](https://doi.org/10.1017/CBO9781107360068).
