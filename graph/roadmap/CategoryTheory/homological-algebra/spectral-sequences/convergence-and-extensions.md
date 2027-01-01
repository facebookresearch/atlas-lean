# Convergence and extensions

Let $F_pC$ be an increasing filtration of a chain complex $C$. Assume that
in every degree $n$, $F_pC_n=0$ for sufficiently small $p$ and $F_pC_n=C_n$
for sufficiently large $p$, with bounds that may depend on $n$. The induced
filtration on homology is

$$
F_p H_n(C)=\operatorname{im}\bigl(H_n(F_p C)\longrightarrow H_n(C)\bigr).
$$

Under these degreewise bounds the entries stabilize, and
$E^\infty_{p,n-p}\cong F_pH_n(C)/F_{p-1}H_n(C)$. In the cohomological case
use a decreasing filtration, with $F^pC^n=C^n$ for sufficiently small $p$
and $F^pC^n=0$ for sufficiently large $p$. Then
$E_\infty^{p,n-p}\cong F^pH^n(C)/F^{p+1}H^n(C)$ for the image filtration
on cohomology. Without the bounds, stabilized entries alone do not imply
this description of the abutment.

The limiting page gives successive quotients. For instance, the filtration $0\subset 2\mathbb Z/4\subset\mathbb Z/4$ has the same two graded groups as a coordinate filtration on $(\mathbb Z/2)^2$. Distinguishing these groups requires an additive extension calculation. For cohomology rings there can also be multiplicative extensions: the associated graded product may fail to determine the product after choosing representatives in the full ring.

A sequence *collapses* at a page if all subsequent differentials vanish. This identifies the limiting page with that page and leaves these extension questions in place.

## Depends on

- [Filtered complexes](spectral-sequences-of-filtered-complexes/filtered-complexes.md): the induced filtration on homology comes from the original filtered subcomplexes.
- [Spectral sequence pages and indexing](pages-and-indexing.md): the shapes of the complexes specify the possible incoming and outgoing differentials.

## Proof depends on

- [Exact couples](exact-couples.md): the filtered complex gives a couple whose derived terms encode how earlier filtered homology maps into later filtered homology.
- [Convergence for finite filtered cochain complexes](spectral-sequences-of-filtered-complexes/filtered-chain-complexes/finite-filtration-cochain-convergence.md)

## Expansion

- Prove that reindexing an increasing filtration $F_pC$ of a chain complex that is finite in each degree as the decreasing filtration $F^pC^n=F_{-p}C_{-n}$ of the cochain complex $C^n=C_{-n}$ identifies $E^\infty_{p,n-p}$ with $E_\infty^{-p,p-n}$ and $F_pH_n(C)/F_{p-1}H_n(C)$ with $F^{-p}H^{-n}(C)/F^{-p+1}H^{-n}(C)$ (not covered in The Stacks Project, Section 12.24).

## Sources

- Charles A. Weibel, [*An Introduction to Homological Algebra*](https://doi.org/10.1017/CBO9781139644136.006), Chapter 5, “Spectral Sequences.”
- The Stacks Project, [Lemma 12.24.11](https://stacks.math.columbia.edu/tag/012W), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`, on convergence when the filtration is finite in each cochain degree.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.005), second edition, “Convergence of Spectral Sequences.”
