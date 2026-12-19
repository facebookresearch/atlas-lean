# Kohn Variational Principle for Scattering

For radial scattering, the Kohn functional of a trial function with asymptotic form $\sin kr+\lambda_t\cos kr$ is stationary at the exact solution with stationary value $\tan\delta$, so its error is second order in the trial-function error.

Let $m,\hbar>0$, let $l\ge0$ be an integer, and let $V:(0,\infty)\to\mathbb{R}$ satisfy $\int_0^1r|V(r)|\,dr<\infty$ and $|V(r)|\le C(1+r)^{-2-\epsilon}$ for $r\ge1$, with $C,\epsilon>0$. Let

$$
H=-\frac{\hbar^2}{2m}\frac{d^2}{dr^2}+\frac{\hbar^2}{2m}\frac{l(l+1)}{r^2}+V(r), \qquad E=\frac{\hbar^2k^2}{2m}, \quad k>0 .
$$

Let $\hat{s}(r)=kr\,j_l(kr)$ and $\hat{c}(r)=-kr\,y_l(kr)$ be the Riccati-Bessel functions, with $\hat{s}\sim\sin(kr-l\pi/2)$ and $\hat{c}\sim\cos(kr-l\pi/2)$. Let $\mathcal{A}$ be the set of trial functions $u_t\in C^2(0,\infty)$ with $u_t(r)=O(r^{l+1})$ and $u_t'(r)=O(r^l)$ as $r\to0$, for which there is $\lambda_t\in\mathbb{R}$ with

$$
u_t-(\hat{s}+\lambda_t\hat{c})\to0, \qquad u_t'-(\hat{s}'+\lambda_t\hat{c}')\to0 \quad (r\to\infty),
$$

and with $(H-E)u_t\in L^1(0,\infty)$ and $u_t(H-E)u_t\in L^1(0,\infty)$. Assume the exact regular solution $u$ has $\sin\delta_l\neq0$ and $\cos\delta_l\neq0$, normalize it as $u=\hat{s}+\lambda\hat{c}+o(1)$, so that $\lambda=\tan\delta_l$, and note $u\in\mathcal{A}$. Define the Kohn functional on $\mathcal{A}$ by

$$
[\lambda](u_t)=\lambda_t-\frac{2m}{\hbar^2k}\int_0^\infty u_t(r)\,(H-E)u_t(r)\,dr .
$$

Then $[\lambda](u)=\tan\delta_l$, and for every $u_t=u+w\in\mathcal{A}$, with $w\to(\lambda_t-\lambda)\hat{c}$ asymptotically,

$$
[\lambda](u_t)=\tan\delta_l-\frac{2m}{\hbar^2k}\int_0^\infty w\,(H-E)w\,dr .
$$

In particular the first variation of $[\lambda]$ at $u$ vanishes in every admissible direction, and the error of the Kohn estimate is quadratic in $w$.

## Context

The Kohn principle and its S-matrix and log-derivative variants are the basis of variational basis-set methods for electron-molecule and reactive atom-diatom scattering, where quadratic error makes modest basis sets accurate.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $(H-E)u=0$, expanding the integral gives $\int u_t(H-E)u_t=\int u(H-E)w+\int w(H-E)w$. Green's identity on $(0,R)$ gives $\int_0^R\left(u(H-E)w-w(H-E)u\right)dr=\frac{\hbar^2}{2m}\left[-uw'+wu'\right]_0^R$; the boundary term at $0$ vanishes by regularity, and at infinity the Riccati-Bessel Wronskian $\hat{s}\hat{c}'-\hat{c}\hat{s}'=-k$ gives the limit $\frac{\hbar^2}{2m}k(\lambda_t-\lambda)$. Substituting into the functional cancels $\lambda_t-\lambda$ and leaves the quadratic remainder. Prerequisites are existence and asymptotics of the regular solution under the decay hypothesis, Riccati-Bessel Wronskians, and justification of the improper integrals by the admissibility conditions; the principle is stationary but not extremal, which is the origin of Kohn anomalies.

## Sources

- W. Kohn, Variational Methods in Nuclear Collision Problems, Phys. Rev. 74, 1763-1772 (1948): [doi:10.1103/PhysRev.74.1763](https://doi.org/10.1103/PhysRev.74.1763)
