# Successive and interval relative cofibration criteria agree

Let $\mathcal C$ be a small category with a chosen zero object and cofibrations containing all isomorphisms and maps out of zero. Pushouts along cofibrations exist and their cobase-change legs are cofibrations. Let $A,B:\operatorname{Ar}[n]\to\mathcal C$ be source $S_n$ diagrams: $A_{ii}=B_{ii}=0$, and every triple $i\le j\le k$ gives the prescribed cofiber square. Let $f:A\to B$ be a natural transformation.

For $i\le j$, write
$$r_{ij}:B_{0i}\amalg_{A_{0i}}A_{0j}\longrightarrow B_{0j}$$
for the induced map. The following are equivalent:

1. Every $r_{i,i+1}$, for $0\le i<n$, is a cofibration.
2. Every $f_{0i}$ and every $r_{ij}$, for $0\le i\le j\le n$, is a cofibration.

The relative pushouts exist because the zero-row maps are cofibrations. The condition is unchanged by replacing a pushout by an isomorphic representative.

## Proof sketch

The map $f_{00}$ between the chosen zero objects is an isomorphism. Inductively, $f_{0,i+1}$ factors through the cobase change of $f_{0i}$ followed by $r_{i,i+1}$, so every zero-row component is a cofibration. Waldhausen's filtered-object argument pastes pushouts successively to express $r_{ij}$ as a composite of cobase changes of the successive relative maps. The converse restricts to consecutive pairs. Isomorphic pushout representatives preserve cofibrations.

## Depends on

- [Categories with cofibrations and weak equivalences without gluing](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Zero-object diagonal stage conditions](../is-stage.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Algebraic and Geometric Topology, Lecture Notes in Mathematics 1126, Springer (1985),318–419 — [§§1.1–1.3, pp320–329; source scan493493972df2e5943ebf21e6dae9abe5991aff04b7f50f55d05810fc84d3325e](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [II9.1/9.3; IV8.2–8.3.1](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
