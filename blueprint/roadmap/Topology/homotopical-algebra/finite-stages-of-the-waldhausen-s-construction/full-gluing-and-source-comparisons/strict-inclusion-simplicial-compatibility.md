# Strict-stage inclusions commute with restriction

For a small full Waldhausen category $\mathcal C$ with a chosen zero object,
the inclusions
$S_n^{\mathrm{str}}(\mathcal C)\to S_n^z(\mathcal C)$ give a map of simplicial
full Waldhausen categories with chosen zeros. Restricting to $wS_n$ gives
a map of simplicial ordinary categories.

## Proof sketch

Inclusion does not change a diagram or its arrows, so it commutes with
precomposition by $\operatorname{Ar}(\alpha)$ for every simplex operator
$\alpha$. It fixes the constant-zero diagram and preserves both morphism
predicates, because they are defined by the same maps before and after
inclusion. A stage pushout along a cofibration in the chosen-zero category is
pointwise. Its pointwise universal property also gives the pushout in the
full zero-object diagonal category, proving exactness. The commutation with
restriction then holds on the weak stage subcategories as well.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [The full Waldhausen gluing axiom](../../../../CategoryTheory/not-yet-classified/waldhausen-gluing-axiom.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Cofibrations and weak equivalences of S-stages](s-stage-cofibrations-and-weak-equivalences.md)
- [Simplicial Waldhausen categories and exact functors](simplicial-waldhausen-categories.md)
- [The interval category](../../../not-yet-classified/stable-infinity-sconstruction/interval-category.md)

## Proof depends on

- [S-stages carry the full Waldhausen structure](s-stage-full-waldhausen-structure.md)
- [Simplex reindexing is Waldhausen exact](simplex-reindexing-exact.md)
- [Relative S-stage cofibrations admit stage pushouts](relative-stage-pushout.md)

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, LNM 1126, Springer (1985), 318–419 — [§1.3, pp. 328–329, restriction of interval diagrams and exact simplex operators](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, *The K-book*, GSM 145, AMS (2013) — [IV Definition 8.3.1, simplicial stage and weak-stage categories](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
- T. Leinster, *Basic Category Theory*, Cambridge University Press (2014) — [§5.2, universal property of a colimit](https://doi.org/10.1017/CBO9781107360068).
