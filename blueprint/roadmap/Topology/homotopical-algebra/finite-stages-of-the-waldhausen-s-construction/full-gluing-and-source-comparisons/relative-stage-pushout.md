# Relative S-stage cofibrations admit stage pushouts

Let $\mathcal C$ be a small category with cofibrations and a chosen zero object. For source $S_n$ stages, let $A\xrightarrow{f}B$ satisfy the relative cofibration criterion, and let $A\to D$ be any stage map. Their pushout in the stage category exists. Its interval values are canonically the pushouts

$$P_{ij}\ \cong\ B_{ij}\amalg_{A_{ij}}D_{ij},$$

and its cobase-change map $D\to P$ is a relative cofibration. Choose the zero object itself for the diagonal pushouts, so $P$ is a strict source stage. With arbitrary zero-object representatives on the diagonals, the same construction gives a zero-object diagonal stage.

## Proof sketch

Subquotient transfer makes each $A_{ij}\to B_{ij}$ a cofibration, so the pointwise pushouts exist. In the zero row, factor the stage arrow as

$$P_i\longrightarrow Q_{ij}:=B_{0i}\amalg_{A_{0i}}D_{0j}\longrightarrow P_j.$$

The first map is a cobase change of the stage cofibration $D_{0i}\to D_{0j}$. The second is the cobase change of $B_{0i}\amalg_{A_{0i}}A_{0j}\to B_{0j}$ along its induced map to $Q_{ij}$. It is also the relative map for $D\to P$, after identifying $Q_{ij}\cong P_i\amalg_{D_{0i}}D_{0j}$. Hence the new filtration arrows and cobase-change relative maps are cofibrations. Choose all quotients $P_j/P_i$. Quotient/pushout interchange identifies these with the pointwise interval pushouts; the identifications commute with all interval maps. The resulting diagram has every prescribed cofiber square. Choosing zero for each diagonal keeps it strict. Pointwise universal properties give the pushout universal property in the full stage subcategory, and the zero-row relative criterion proves the cobase-change assertion.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)

## Proof depends on

- [Successive and interval relative cofibration criteria agree](relative-cofibration-criterion.md)
- [Relative cofibrations induce cofibrations on subquotients](subquotient-cofibration-transfer.md)
- [Subquotient functors preserve relative stage pushouts](subquotient-pushout-comparison.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Lemma 1.1.1 and proof, pp. 322–323; Lemma 1.1.2 and Proposition 1.1.4, pp. 323–324](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [II§9; IV Definitions 8.2–8.3](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
