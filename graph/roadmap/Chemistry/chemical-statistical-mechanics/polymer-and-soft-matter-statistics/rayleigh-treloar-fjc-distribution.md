# Rayleigh-Treloar Exact End-to-End Distribution of the Freely-Jointed Chain

The end-to-end vector of an $n$-segment freely-jointed chain with segment length $b$ has an exact density given by Fourier inversion of $\big(\sin(kb)/(kb)\big)^n$, which is a finite alternating sum of polynomial pieces; as $n\to\infty$ it converges to the Gaussian density with $\langle R^2\rangle=nb^2$.

Let $b>0$ and $n\ge 2$, and let $u_1,\dots,u_n$ be independent random vectors uniformly distributed on the unit sphere in $\mathbb{R}^3$. Let $R=b\sum_{i=1}^nu_i$. Then:

1. The characteristic function is $\mathbb{E}\,e^{ik\cdot R}=\big(\sin(|k|b)/(|k|b)\big)^n$, and $\langle|R|^2\rangle=nb^2$.

2. $R$ has a rotation-invariant density $p_n(R)=p_n(r)$, $r=|R|$, vanishing for $r>nb$. For $n\ge 3$ and $r>0$,

    $$
    p_n(r)=\frac{1}{2\pi^2r}\int_0^\infty k\,\sin(kr)\left(\frac{\sin kb}{kb}\right)^n dk ,
    $$

    and for $n\ge 2$ and $0<r<nb$ this equals the Treloar form

    $$
    p_n(r)=\frac{1}{2^{n+1}\pi\,(n-2)!\,b^2\,r}\sum_{j=0}^{\lfloor(n-r/b)/2\rfloor}(-1)^j\binom{n}{j}\left(n-2j-\frac rb\right)^{n-2}.
    $$

3. (Gaussian limit) Uniformly in $x\in\mathbb{R}^3$,

$$
\lim_{n\to\infty}\Big|\,n^{3/2}b^3\,p_n\big(\sqrt n\,b\,x\big)-\Big(\frac{3}{2\pi}\Big)^{3/2}e^{-3|x|^2/2}\Big|=0 .
$$

For example $p_2(r)=1/(8\pi b^2r)$ on $(0,2b)$, and $p_3(r)=1/(8\pi b^3)$ for $r<b$ and $p_3(r)=(3-r/b)/(16\pi b^2r)$ for $b<r<3b$.

## Context

The freely-jointed chain is the simplest microscopic model of a flexible polymer, and its exact end-to-end distribution, Rayleigh's random-flight problem, underlies the entropic elasticity of rubber. The Gaussian limit justifies the Gaussian chain used throughout polymer theory, while the exact form captures finite extensibility.

## Depends on

None.

## Proof depends on

None.

## Expansion

The characteristic function of a uniform unit vector is $\sin|k|/|k|$, and independence gives item 1, with $\langle|R|^2\rangle=nb^2$ from orthogonality of independent centered vectors. For $n\ge 3$ the characteristic function is integrable, so Fourier inversion with the radial reduction $\int_{S^2}e^{ik\cdot R}\,d\Omega=4\pi\sin(kr)/(kr)$ gives the integral; expanding $\sin^n$ in exponentials and evaluating the resulting integrals by contour or distributional methods yields the piecewise-polynomial Treloar sum, valid also for $n=2$ by direct computation. Item 3 is the local central limit theorem for densities, since each $u_i$ has covariance $\frac13I$ and an integrable characteristic-function power. Prerequisites: Fourier inversion in $\mathbb{R}^3$ for radial functions, the finite-difference evaluation of $\int_0^\infty\sin(kr)\sin^n(kb)k^{1-n}dk$, and a local CLT with uniform convergence.

## Sources

- L. R. G. Treloar, The statistical length of long-chain molecules, Trans. Faraday Soc. 42 (1946) 77-82, [doi:10.1039/TF9464200077](https://doi.org/10.1039/TF9464200077)
