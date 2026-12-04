# Complete and cocomplete category context

Fix a diagram universe $w$ and an ordinary category $\mathcal C$. The category is complete and cocomplete in $w$ when every functor $F:I\to\mathcal C$, with $I$ having $w$-small objects and hom sets, has both a limit and a colimit. A limit consists of an object $L$ and a compatible family $L\to F(i)$ through which every other compatible cone factors uniquely. A colimit is the dual universal compatible family $F(i)\to Q$. These conditions quantify over all diagrams of that size, rather than only finite diagrams.

This is the completeness context used for the model categories in Riehl Definition11.3.1 and hence for Definitions11.4.1,11.4.6 and11.4.7. A finite-limit and finite-colimit model datum is supplemented by these conditions when it is used in that context; the selected model classes stay the same. No equivalence between a chosen spectral model and a stable infinity-category is asserted by this definition.

## Depends on

- [Ordinary category](../../../../CategoryTheory/categories-and-functors/category.md)
- [Ordinary functor](../../../../CategoryTheory/categories-and-functors/functor.md)

## Sources

- E. Riehl, *Categorical Homotopy Theory*, Cambridge University Press, 2014 — [published source](https://emilyriehl.github.io/files/cathtpy.pdf), Definition11.3.1, p.138, and Definitions11.4.1,11.4.6–7, pp.143–144.
