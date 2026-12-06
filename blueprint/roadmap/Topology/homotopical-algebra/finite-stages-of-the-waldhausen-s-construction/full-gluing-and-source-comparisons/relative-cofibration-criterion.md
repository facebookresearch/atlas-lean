# Successive and interval relative cofibration criteria agree

Let $\mathcal C$ be a small category with a chosen zero and a subcategory of
cofibrations. The cofibrations contain isomorphisms and maps out of zero, are
closed under composition, and admit pushouts along arbitrary maps with
cofibration cobase-change legs. Let $f:A\to B$ be a map of chosen-zero
$S_n$ stages. The following are equivalent:

1. $f$ is an S-stage cofibration, i.e. every successive relative map $r_{i,i+1}(f)$ is a cofibration.
2. Every component $f_{0i}$ and every relative map $r_{ij}(f)$, for $0\leq i\leq j\leq n$, is a cofibration.

## Proof sketch

Fix $i$, and put $U_j=B_{0i}\amalg_{A_{0i}}A_{0j}$ for $j\ge i$. The map
$U_i\to B_{0i}$ is an isomorphism. If $U_j\to B_{0j}$ is a cofibration, its
cobase change along $U_j\to U_{j+1}$ is the map
$U_{j+1}\to B_{0j}\amalg_{A_{0j}}A_{0,j+1}$ by pushout pasting. Compose it
with $r_{j,j+1}(f)$ to obtain $r_{i,j+1}(f)$. Both legs are cofibrations,
so induction gives every $r_{ij}(f)$. For $i=0$, $f_{0j}$ is $r_{0j}(f)$
under $U_j\cong A_{0j}$, since $A_{00}\to B_{00}$ is an isomorphism. The
converse is restriction to successive indices.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Cofibrations and weak equivalences of S-stages](s-stage-cofibrations-and-weak-equivalences.md)

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, LNM 1126, Springer (1985), 318–419 — [Cof 1–3, p. 320; Lemma 1.1.3 and Proposition 1.1.4, p. 324](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, *The K-book*, GSM 145, AMS (2013) — [II Definition 9.1, including the subcategory condition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
