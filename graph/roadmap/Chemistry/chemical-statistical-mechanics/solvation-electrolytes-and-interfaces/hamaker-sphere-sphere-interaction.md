# Hamaker Pairwise-Summation Formula for Spheres

Summing a pairwise $-C/r^6$ attraction over two homogeneous spheres gives Hamaker's closed-form energy, which diverges like $-AR_1R_2/(6h(R_1+R_2))$ as the gap $h$ closes and decays like $-\frac{16}{9}AR_1^3R_2^3/d^6$ at large separation.

Let $C>0$, let $\rho_1,\rho_2>0$ be number densities, and let $B_1,B_2\subset\mathbb{R}^3$ be balls of radii $R_1,R_2>0$ whose centers are at distance $d>R_1+R_2$. Define the pairwise-additive energy

$$
U(d)=-C\rho_1\rho_2\int_{B_1}\int_{B_2}\frac{dx\,dy}{\lvert x-y\rvert^6},
$$

and the Hamaker constant $A=\pi^2C\rho_1\rho_2$. Then

$$
U(d)=-\frac{A}{6}\left[\frac{2R_1R_2}{d^2-(R_1+R_2)^2}+\frac{2R_1R_2}{d^2-(R_1-R_2)^2}+\ln\frac{d^2-(R_1+R_2)^2}{d^2-(R_1-R_2)^2}\right].
$$

With gap $h=d-R_1-R_2$, as $h\to 0^+$,

$$
U(d)=-\frac{AR_1R_2}{6(R_1+R_2)h}+O(\lvert\ln h\rvert),
$$

and as $d\to\infty$, $U(d)=-\frac{16}{9}\frac{AR_1^3R_2^3}{d^6}+O(d^{-8})$.

## Context

Hamaker's formula is the classical expression for the van der Waals attraction between colloidal particles and supplies the attractive half of DLVO theory for spheres. Its constant $A$ is the quantity that Lifshitz theory later computes from dielectric spectra.

## Depends on

None.

## Proof depends on

None.

## Expansion

First integrate over $y\in B_2$: for a point at distance $t>R_2$ from the center of $B_2$, $\int_{B_2}\lvert x-y\rvert^{-6}dy=\frac{4\pi R_2^3}{3(t^2-R_2^2)^3}$, by shell integration. Then integrate this radial function over $B_1$ using spherical shells about the center of $B_1$ and the distribution of $t$ on each shell, reducing to rational integrals in one variable whose antiderivative gives the bracket. The small-gap asymptotic comes from $d^2-(R_1+R_2)^2=h(2R_1+2R_2+h)$, the other two terms being bounded or logarithmic; the large-$d$ asymptotic is the Taylor expansion of the bracket, consistent with $-C\rho_1\rho_2\lvert B_1\rvert\lvert B_2\rvert/d^6$. Prerequisites are Fubini for nonnegative integrands, the shell (Newton-type) integration formula, and elementary asymptotics.

## Sources

- H. C. Hamaker, The London-van der Waals attraction between spherical particles, Physica 4 (1937) 1058-1072. [doi:10.1016/S0031-8914(37)80203-7](https://doi.org/10.1016/S0031-8914%2837%2980203-7)
