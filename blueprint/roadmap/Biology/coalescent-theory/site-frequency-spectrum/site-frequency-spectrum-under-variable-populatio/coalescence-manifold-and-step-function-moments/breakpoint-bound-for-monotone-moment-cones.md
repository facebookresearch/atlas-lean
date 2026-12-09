# Breakpoint bound for monotone moment cones

This page concerns moments with exponents in a finite set $A$ of nonnegative monotone densities on $[0,1]$. It asks how many breakpoints a monotone step density needs so that, up to closure, its moments reach every moment vector of a monotone density of the same kind.

**Setting.** Let $A\subset\mathbb N$ be finite with $|A|$ elements. Let $M^{\uparrow}(A)$ and $M^{\downarrow}(A)$ be the Euclidean closures in $\mathbb R^A$ of the sets of moment vectors $\big(\int_0^1x^af(x)\,dx\big)_{a\in A}$ of nonnegative nondecreasing, respectively nonincreasing, functions $f$ on $[0,1]$. A nonnegative step function on $[0,1]$ with at most $k$ breakpoints is a function $f=y_1\mathbf 1_{[0,s_1]}+\sum_{i=2}^{k+1}y_i\mathbf 1_{(s_{i-1},s_i]}$ with $0<s_1<\dots<s_k<s_{k+1}=1$ and $y_1,\dots,y_{k+1}\ge0$, where $\mathbf 1_I$ is the indicator function of the interval $I$; it is nondecreasing when $y_1\le\dots\le y_{k+1}$ and nonincreasing when $y_1\ge\dots\ge y_{k+1}$. For $k\in\mathbb N$ let $M^{\uparrow}_k(A)$ and $M^{\downarrow}_k(A)$ be the closures of the sets of moment vectors $\big(\int_0^1x^af(x)\,dx\big)_{a\in A}$ of nonnegative nondecreasing, respectively nonincreasing, step functions $f$ on $[0,1]$ with at most $k$ breakpoints. Here $\lfloor x\rfloor$ is the largest integer at most $x$.

**Theorem.** $M^{\uparrow}_k(A)=M^{\uparrow}(A)$ and $M^{\downarrow}_k(A)=M^{\downarrow}(A)$ if and only if $k\ge\lfloor|A|/2\rfloor$.

## Depends on

None.

## Proof depends on

None.

## Expansion

For monotone densities the cone is the conical hull of the moments of normalized indicator functions of $(t,1]$ (nondecreasing case) or $[0,t]$ (nonincreasing case), which halves the count.

## Sources

- Z. Rosen, G. Scholten, C. Vinzant, "Sparse moments of univariate step functions and allele frequency spectra", arXiv:2012.14467 (2020), Propositions 2.4 and 2.5 (Main Theorem 2), <https://doi.org/10.48550/arXiv.2012.14467>; published in *Vietnam Journal of Mathematics* 50(2) (2022) 523–544, <https://doi.org/10.1007/s10013-022-00548-5>. Locators follow arXiv v1.
