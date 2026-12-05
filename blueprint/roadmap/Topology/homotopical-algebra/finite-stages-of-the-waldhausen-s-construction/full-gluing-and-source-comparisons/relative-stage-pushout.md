# Relative S-stage cofibrations admit stage pushouts

Let $\mathcal C$ be a small category with cofibrations and a chosen zero object. In either diagonal convention, let $A\xrightarrow{f}B$ be an S-stage cofibration and let $A\to D$ be any stage map. Their pushout in the stage category exists. Its interval values are canonically the pushouts

$$P_{ij}\ \cong\ B_{ij}\amalg_{A_{ij}}D_{ij},$$

and its cobase-change map $D\to P$ is an S-stage cofibration. In the chosen-zero convention use $0$ for each diagonal pushout; in the zero-object diagonal convention any representative of that pushout is allowed.

## Proof sketch

For the chosen-zero convention, subquotient transfer makes each $A_{ij}\to B_{ij}$ a cofibration, so the pointwise pushouts exist. Write $P_i=P_{0i}$ for the zero row. Factor the stage arrow as

$$P_i\longrightarrow Q_{ij}:=B_{0i}\amalg_{A_{0i}}D_{0j}\longrightarrow P_j.$$

The first map is a cobase change of the stage cofibration $D_{0i}\to D_{0j}$. The second is the cobase change of $B_{0i}\amalg_{A_{0i}}A_{0j}\to B_{0j}$ along its induced map to $Q_{ij}$. It is also the relative map for $D\to P$, after identifying $Q_{ij}\cong P_i\amalg_{D_{0i}}D_{0j}$. Hence the new filtration arrows and cobase-change relative maps are cofibrations. Choose all quotients $P_j/P_i$. Quotient/pushout interchange identifies these with the pointwise interval pushouts; the identifications commute with all interval maps. For $i\le j\le k$, the arrow $P_j/P_i\to P_k/P_i$ is a cobase change of $P_j\to P_k$. Its pushout along $P_j/P_i\to 0$ is $P_k/P_j$ by the universal property of these quotients. Thus all cofiber squares hold. Choosing $0$ for each diagonal keeps the stage in the chosen-zero category. For the other convention, normalize the three diagrams and transport the pointwise pushout squares and the relative maps along the normalization isomorphisms. Any diagonal pushout of a span of zero objects is zero. In both cases the pointwise universal properties give the pushout in the full stage subcategory.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Cofibrations and weak equivalences of S-stages](s-stage-cofibrations-and-weak-equivalences.md)

## Proof depends on

- [Successive and interval relative cofibration criteria agree](relative-cofibration-criterion.md)
- [Relative cofibrations induce cofibrations on subquotients](subquotient-cofibration-transfer.md)
- [Subquotient functors preserve relative stage pushouts](subquotient-pushout-comparison.md)

- [IsZero stage diagonals can be normalized to chosen zero](strict-diagonal-normalization.md)
- [Strict normalization respects relative cofibrations](normalization-cofibration-compatibility.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Lemma 1.1.1 and proof, pp. 322–323; Lemma 1.1.2 and Proposition 1.1.4, pp. 323–324](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [II§9; IV Definitions 8.2–8.3](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
