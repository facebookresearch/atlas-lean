# Convergence and extensions

For an increasing filtration of a chain complex $C$ with $F_pC=0$ for all sufficiently small $p$ and $F_pC=C$ for all sufficiently large $p$, the filtration on the abutment comes from images:

$$
F_p H_n(C)=\operatorname{im}\bigl(H_n(F_p C)\longrightarrow H_n(C)\bigr).
$$

Convergence identifies $E^\infty_{p,n-p}$ with $F_pH_n(C)/F_{p-1}H_n(C)$. The cohomological version uses a decreasing filtration and identifies $E_\infty^{p,n-p}$ with $F^pH^n/F^{p+1}H^n$. A finite filtration in each degree, as in the usual first-quadrant filtered complex, is a standard setting for this identification. For unbounded filtrations, check the convergence hypotheses separately; stabilized entries by themselves do not prove that the graded pieces come from the intended abutment.

The limiting page gives successive quotients. For instance, the filtration $0\subset 2\mathbb Z/4\subset\mathbb Z/4$ has the same two graded groups as a coordinate filtration on $(\mathbb Z/2)^2$. Distinguishing these groups requires an additive extension calculation. For cohomology rings there can also be multiplicative extensions: the associated graded product may fail to determine the product after choosing representatives in the full ring.

A sequence *collapses* at a page if all subsequent differentials vanish. This identifies the limiting page with that page and leaves these extension questions in place.

## Depends on

- [Filtered complexes](filtered-complexes.md): the induced filtration on homology comes from the original filtered subcomplexes.
- [Pages and indexing](pages-and-indexing.md): stabilization of an entry follows from the possible incoming and outgoing bidegrees.

## Sources

- Charles A. Weibel, [*An Introduction to Homological Algebra*](https://doi.org/10.1017/CBO9781139644136), Chapter 5, for convergence conditions and abutment filtrations.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.005), second edition, “Convergence of Spectral Sequences.”
