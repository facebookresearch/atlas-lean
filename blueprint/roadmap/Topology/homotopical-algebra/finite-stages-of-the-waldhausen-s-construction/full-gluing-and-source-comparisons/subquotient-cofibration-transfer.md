# Relative cofibrations induce cofibrations on subquotients

Let $f:A\to B$ be a map of source $S_n$ stages in a small category with cofibrations and a chosen zero object. Suppose $f$ satisfies the successive zero-row relative cofibration criterion. Then every $f_{ij}:A_{ij}\to B_{ij}$ is a cofibration and, for every $0\le i\le j\le k\le n$, the induced map

$$B_{ij}\amalg_{A_{ij}}A_{ik}\longrightarrow B_{ik}$$

is a cofibration. Thus the map on every cofiber triple satisfies the relative cofibration condition.

## Proof sketch

For a map of cofibration sequences $X\to Y\to Y/X$, with $X'\amalg_XY\to Y'$ a cofibration, its quotient map $Y/X\to Y'/X'$ is the cobase change of that relative cofibration along $X'\to0$. Apply this quotient calculation to the interval relative cofibrations obtained from the zero row. Waldhausen's Lemma 1.1.3 gives the relative map for each strict triple. When $i=j$ it is the component cofibration just obtained; when $j=k$ it is an identity after the canonical pushout identification. These also cover all equal-index cases.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)

## Proof depends on

- [Successive and interval relative cofibration criteria agree](relative-cofibration-criterion.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Lemma 1.1.2, p. 323; Lemma 1.1.3 and Proposition 1.1.4, p. 324](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [IV Definitions 8.2–8.3, including the degree-one cofibration convention](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
