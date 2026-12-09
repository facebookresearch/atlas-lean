# Breakpoint bound for step-function moment cones

How many breakpoints must a nonnegative step density on $[0,1]$ have so that, up to closure, its moments with exponents in a finite set $A$ reach every moment vector of a nonnegative measure on $[0,1]$? This page answers that question for step densities that need not be monotone.

**Setting.** For a finite set $A\subset\mathbb N$ with $|A|$ elements let

$$M(A)=\overline{\Big\{\big(\textstyle\int_0^1x^a\,d\mu\big)_{a\in A}:\mu\text{ a nonnegative Borel measure on }[0,1]\Big\}}$$

be the moment cone, where the bar denotes Euclidean closure in $\mathbb R^A$. A nonnegative step function on $[0,1]$ with at most $k$ breakpoints is a function $f=y_1\mathbf 1_{[0,s_1]}+\sum_{i=2}^{k+1}y_i\mathbf 1_{(s_{i-1},s_i]}$ with $0<s_1<\dots<s_k<s_{k+1}=1$ and $y_1,\dots,y_{k+1}\ge0$, where $\mathbf 1_I$ is the indicator function of the interval $I$. For $k\in\mathbb N$ let $M_k(A)$ be the closure of the set of moment vectors $\big(\int_0^1x^af(x)\,dx\big)_{a\in A}$ of nonnegative step functions $f$ on $[0,1]$ with at most $k$ breakpoints (at most $k+1$ constant pieces).

**Theorem.** $M_k(A)=M(A)$ if and only if $k\ge|A|-1$.

## Depends on

None.

## Proof depends on

- [Proper faces of the moment cone are simplicial](proper-faces-of-the-moment-cone-are-simplicial.md)

## Expansion

Shifting exponents does not change the cone, $M(A)=M(\{a-\min A:a\in A\})$, so one may assume $0\in A$; then $M(A)$ is the conical hull of the moment curve $t\mapsto(t^a)_{a\in A}$ on $[0,1]$ and is dual to the polynomials supported on $A$ that are nonnegative on $[0,1]$. A boundary point is the moment vector of a measure supported on the zeros of a nonnegative polynomial with support $A$. A step function with $k$ breakpoints can approximate any measure with few atoms, which gives the upper bound. Conversely the step-function moments meet the boundary of $M(A)$ in a set of dimension at most $k$, while the boundary has dimension $|A|-1$, so fewer breakpoints cannot fill the cone.

## Sources

- Z. Rosen, G. Scholten, C. Vinzant, "Sparse moments of univariate step functions and allele frequency spectra", arXiv:2012.14467 (2020), Theorem 1.5 and Corollary 1.12 (Main Theorem 1), <https://doi.org/10.48550/arXiv.2012.14467>; published in *Vietnam Journal of Mathematics* 50(2) (2022) 523–544, <https://doi.org/10.1007/s10013-022-00548-5>. Locators follow arXiv v1.
