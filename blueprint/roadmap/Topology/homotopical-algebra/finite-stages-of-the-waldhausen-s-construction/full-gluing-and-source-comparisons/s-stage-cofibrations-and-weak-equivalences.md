# Cofibrations and weak equivalences of S-stages

Let $\mathcal C$ be a category with cofibrations and a chosen zero $0$, with
weak equivalences when the latter are used. In either $S_n^{\mathrm{str}}(\mathcal C)$
or $S_n^z(\mathcal C)$, a natural transformation $f:A\to B$ is an **S-stage
cofibration** if for every $0\leq i<n$ the canonical map

$$
r_{i,i+1}(f):B_{0i}\amalg_{A_{0i}}A_{0,i+1}\longrightarrow B_{0,i+1}
$$

is a cofibration in $\mathcal C$. For any $0\leq i\leq j\leq n$ write
$r_{ij}(f)$ for the same relative map with $j$ in place of $i+1$. The pushout
exists because $A_{0i}\to A_{0j}$ is a cofibration. Its map to $B_{0j}$ is
induced by $B_{0i}\to B_{0j}$ and $f_{0j}$. The condition does not depend on a
choice of pushout: changing representatives precomposes the map by an
isomorphism. The successive test is empty at $n=0$.

A map of stages is a **weak equivalence** if every component $f_{ij}$ is a
weak equivalence in $\mathcal C$. Write $wS_n^{\mathrm{str}}(\mathcal C)$ or
$wS_n^z(\mathcal C)$ for the subcategory with all stage objects and just these
maps. Both conventions use the same morphism predicates on their common objects.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, LNM 1126, Springer (1985), 318–419 — [Lemma 1.1.3 and Proposition 1.1.4, p. 324, successive cofibrations; §1.3, pp. 328–329, objectwise weak equivalences](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, *The K-book*, GSM 145, AMS (2013) — [IV Definition 8.3, filtered objects and stage morphisms](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
