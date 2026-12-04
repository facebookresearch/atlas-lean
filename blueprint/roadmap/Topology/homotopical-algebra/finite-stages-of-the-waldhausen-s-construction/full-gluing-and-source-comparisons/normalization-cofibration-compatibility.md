# Strict normalization respects relative cofibrations

Let $\mathcal C$ be a small category with cofibrations and a chosen zero object. For a map $f:A\to B$ of zero-object diagonal $S_n$ stages, choose strict diagonal normalizations $NA$, $NB$ and their natural isomorphisms $\varepsilon_A:NA\cong A$, $\varepsilon_B:NB\cong B$. Put $Nf=\varepsilon_B^{-1}f\varepsilon_A$. The map $f$ satisfies the successive zero-row relative cofibration condition if and only if $Nf$ does. The analogous interval conditions are also equivalent.

## Proof sketch

The two natural isomorphisms induce canonical isomorphisms between the relative pushouts for $f$ and $Nf$. Under these isomorphisms each relative map is the conjugate of the other. Cofibrations contain isomorphisms and are closed under composition, so the predicates agree in both directions. The same calculation identifies all interval maps; apply the successive/interval criterion to the strict normalization. Since its off-diagonal components are unchanged, no index-collapse coherence for the normalization inverse is needed.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)

## Proof depends on

- [Successive and interval relative cofibration criteria agree](relative-cofibration-criterion.md)
- [IsZero stage diagonals can be normalized to chosen zero](strict-diagonal-normalization.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Isomorphisms and cofibrations, Cof 1, p. 320; equivalence for choices, Proposition 1.1.4, p. 324](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [II§9; IV Definition 8.3](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
