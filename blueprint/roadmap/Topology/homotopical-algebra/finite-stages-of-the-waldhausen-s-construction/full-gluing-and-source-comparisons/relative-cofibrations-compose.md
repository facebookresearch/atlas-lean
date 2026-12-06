# Relative S-stage cofibrations are closed under composition

Let $\mathcal C$ be a small category with cofibrations and a chosen zero object. Let $A\xrightarrow{f}B\xrightarrow{g}D$ be composable maps of chosen-zero $S_n$ stages. If $f$ and $g$ are S-stage cofibrations, then $g\circ f$ is an S-stage cofibration.

## Proof sketch

Fix $i\le j$. The relative map for the composite factors as

$$D_{0i}\amalg_{A_{0i}}A_{0j}\longrightarrow D_{0i}\amalg_{B_{0i}}B_{0j}\longrightarrow D_{0j}.$$

The first arrow is the cobase change, along the induced map from $B_{0i}\amalg_{A_{0i}}A_{0j}$ to $D_{0i}\amalg_{A_{0i}}A_{0j}$, of the relative cofibration $B_{0i}\amalg_{A_{0i}}A_{0j}\to B_{0j}$. The second is the relative cofibration for $g$. Pushout associativity identifies their composite with the relative map for $gf$. Cobase change and composition in $\mathcal C$ preserve cofibrations. Apply the interval criterion and then restrict to consecutive indices.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Cofibrations and weak equivalences of S-stages](s-stage-cofibrations-and-weak-equivalences.md)

## Proof depends on

- [Successive and interval relative cofibration criteria agree](relative-cofibration-criterion.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Lemma 1.1.1, pp. 322–323; Lemma 1.1.3, p. 324](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [II§9; IV Definitions 8.2–8.3](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
