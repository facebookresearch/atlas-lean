# Proper faces of the moment cone are simplicial

The moment cone of a finite exponent set $A$ is the closed convex cone of moment vectors of nonnegative measures on $[0,1]$. This page describes the shape of the faces from which the boundary of this cone is assembled.

**Setting.** For a finite set $A\subset\mathbb N$ let

$$M(A)=\overline{\Big\{\big(\textstyle\int_0^1x^a\,d\mu\big)_{a\in A}:\mu\text{ a nonnegative Borel measure on }[0,1]\Big\}}$$

be the moment cone, where the bar denotes Euclidean closure in $\mathbb R^A$. A face of a closed convex cone $C$ is a convex subcone $F\subseteq C$ such that whenever $u,v\in C$ and $u+v\in F$, both $u$ and $v$ lie in $F$; the face is proper when $F\ne C$. A face $F$ is simplicial when it is the conical hull of $\dim F$ linearly independent vectors, where $\dim F$ is the dimension of the linear span of $F$.

**Theorem.** All proper faces of $M(A)$ are simplicial.

## Depends on

None.

## Proof depends on

None.

## Expansion

Shifting exponents does not change the cone, $M(A)=M(\{a-\min A:a\in A\})$, so one may assume $0\in A$; then $M(A)$ is the conical hull of the moment curve $t\mapsto(t^a)_{a\in A}$ on $[0,1]$. A boundary point is the moment vector of a measure supported on the zeros of a nonnegative polynomial with support $A$; positivity of the generalized Vandermonde determinants $\det\big(r_j^{a_i}\big)$ for $0\le r_1<\dots<r_n\le1$ shows that distinct points of the moment curve are linearly independent, so every proper face is simplicial.

## Sources

- Z. Rosen, G. Scholten, C. Vinzant, "Sparse moments of univariate step functions and allele frequency spectra", arXiv:2012.14467 (2020), Corollary 1.9, <https://doi.org/10.48550/arXiv.2012.14467>; published in *Vietnam Journal of Mathematics* 50(2) (2022) 523–544, <https://doi.org/10.1007/s10013-022-00548-5>. Locators follow arXiv v1.
