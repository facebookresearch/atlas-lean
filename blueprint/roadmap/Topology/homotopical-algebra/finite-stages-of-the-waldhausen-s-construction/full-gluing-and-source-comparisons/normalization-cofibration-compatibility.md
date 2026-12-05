# Strict normalization respects relative cofibrations

Let $\mathcal C$ be a small category with cofibrations and a chosen zero
object. For a map $f:A\to B$ of zero-object diagonal stages and their normalized
chosen-zero stages, put $Nf=\varepsilon_B^{-1}f\varepsilon_A$. Then $f$ is an
S-stage cofibration if and only if $Nf$ is. For each $i\leq j$, the same
equivalence holds for the respective interval maps $r_{ij}(f)$ and $r_{ij}(Nf)$.

## Proof sketch

The isomorphisms of diagrams identify the two pushout spans defining each
$r_{ij}$ and therefore identify their pushouts. The maps to the two bottom
row targets correspond under this pushout isomorphism and $\varepsilon_{B,0j}$.
Since a cofibration remains a cofibration after composing with isomorphisms
on either side, each interval map is a cofibration exactly when its conjugate
is. Use this for the successive pairs to get the first assertion.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Cofibrations and weak equivalences of S-stages](s-stage-cofibrations-and-weak-equivalences.md)

## Proof depends on

- [Zero-object diagonals can be normalized to the chosen zero](strict-diagonal-normalization.md)

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, LNM 1126, Springer (1985), 318–419 — [Cof 1 and Cof 3, p. 320; Proposition 1.1.4, p. 324, relative maps](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, *The K-book*, GSM 145, AMS (2013) — [II Definition 9.1, cofibration subcategory](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
- T. Leinster, *Basic Category Theory*, Cambridge University Press (2014) — [§1.3, natural isomorphisms and equivalences; §5.2, colimits and their universal property](https://doi.org/10.1017/CBO9781107360068).
