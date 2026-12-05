# Subquotient functors preserve relative stage pushouts

Let $\mathcal C$ be a small category with cofibrations and a chosen zero object. Let $A\xrightarrow{f}B$ be an S-stage cofibration of chosen-zero $S_n$ stages in $\mathcal C$, and $A\to D$ any stage map. Form the zero-row pushouts

$$P_j=B_{0j}\amalg_{A_{0j}}D_{0j}.$$

For $i\le j$, suppose the induced map $P_i\to P_j$ is a cofibration, so $P_j/P_i:=P_j\amalg_{P_i}0$ exists. There is a canonical isomorphism

$$P_j/P_i\ \cong\ B_{ij}\amalg_{A_{ij}}D_{ij}.$$

The pushout on the right exists by subquotient cofibration transfer. These isomorphisms commute with the interval maps induced by the given diagrams.

## Proof sketch

Replace $B_{ij}$, $A_{ij}$ and $D_{ij}$ by their prescribed pushouts of the zero-row maps along zero. Quotienting the zero-row pushout and pushing out the three quotients compute the colimit of the same finite diagram. The universal properties give mutually inverse canonical maps. The same universal properties prove compatibility with every interval map. This is the quotient/pushout interchange in the proof of Waldhausen's Lemma 1.1.2; it uses existence of the displayed cofibration pushouts.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Cofibrations and weak equivalences of S-stages](s-stage-cofibrations-and-weak-equivalences.md)

## Proof depends on

- [Relative cofibrations induce cofibrations on subquotients](subquotient-cofibration-transfer.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Proof of Lemma 1.1.2, pp. 323–324; Proposition 1.1.4, p. 324](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [II§9; IV Definition 8.3](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
