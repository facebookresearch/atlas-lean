# Moment cones are projected spectrahedra

The moment cone of a finite exponent set $A$ and its monotone analogues are convex cones in $\mathbb R^A$. This page asks how they relate to the cone of consecutive moments up to degree $\max A$, and what kind of computational problem it is to test membership in them or to find nearest points in them.

**Setting.** For a finite set $A\subset\mathbb N$ let $\max A$ be its largest element and let

$$M(A)=\overline{\Big\{\big(\textstyle\int_0^1x^a\,d\mu\big)_{a\in A}:\mu\text{ a nonnegative Borel measure on }[0,1]\Big\}}$$

be the moment cone, where the bar denotes Euclidean closure in $\mathbb R^A$. In particular, $M(\{0,1,\dots,\max A\})$ is the moment cone of all consecutive exponents $0,1,\dots,\max A$. Let $M^{\uparrow}(A)$ and $M^{\downarrow}(A)$ be the closures of the sets of moment vectors $\big(\int_0^1x^af(x)\,dx\big)_{a\in A}$ of nonnegative nondecreasing, respectively nonincreasing, functions $f$ on $[0,1]$. A spectrahedron is a set of the form $\{\mathbf x\in\mathbb R^n:A_0+\sum_{i=1}^nx_iA_i\succeq0\}$, where $A_0,\dots,A_n$ are real symmetric matrices and $X\succeq0$ means that $X$ is positive semidefinite. A linear projection of a set is its image under a linear map, here from $\mathbb R^{\max A+1}$ to $\mathbb R^A$. A semidefinite program optimizes a linear function of variables subject to linear matrix inequalities of this form. The membership problem for a cone asks whether a given vector lies in it, and the nearest-point problem asks for a point of the cone at least Euclidean distance from a given vector.

**Theorem.** $M(A)$, $M^{\uparrow}(A)$ and $M^{\downarrow}(A)$ are linear projections of the spectrahedron $M(\{0,1,\dots,\max A\})$, so membership and nearest-point problems are semidefinite programs.

## Depends on

None.

## Proof depends on

None.

## Sources

- Z. Rosen, G. Scholten, C. Vinzant, "Sparse moments of univariate step functions and allele frequency spectra", arXiv:2012.14467 (2020), Corollary 4.2 and Section 4, <https://doi.org/10.48550/arXiv.2012.14467>; published in *Vietnam Journal of Mathematics* 50(2) (2022) 523–544, <https://doi.org/10.1007/s10013-022-00548-5>. Locators follow arXiv v1.
