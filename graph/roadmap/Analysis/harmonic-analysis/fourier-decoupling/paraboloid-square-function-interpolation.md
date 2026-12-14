# Interpolation estimate for a product of cap square functions

Let $n\ge 2$, $0<\delta\le 1/2$, $N=\delta^{-1}$, $0<\nu\le 1$, and $\varepsilon>0$. Let

$$
\frac{2n}{n-1}\le p\le\infty,
\qquad
q=\frac{p(n-1)}{n},
$$

with $q=\infty$ and $1/p=0$ when $p=\infty$. Let $\tau_1,\ldots,\tau_n$ be [$\nu$-transverse caps](paraboloid-transverse-caps.md) on $P^{n-1}$. Let $f_i$ have Fourier support in the $\delta$-neighborhood of $\tau_i$ and finite [decoupled norms $\|f_i\|_{q,\delta}$](paraboloid-decoupled-lp-norm.md). For $\theta\in\mathcal P_\delta$, let $f_{i,\theta}$ be the Fourier restriction of $f_i$ to $\theta$.

For every Euclidean ball $B_N\subset\mathbb R^n$ of radius $N$,

$$
\left\|
\left[
\prod_{i=1}^n
\left(\sum_{\theta\in\mathcal P_\delta}|f_{i,\theta}|^2\right)^{1/2}
\right]^{1/n}
\right\|_{L^p(B_N)}
\le
C_{\varepsilon,\nu,n,p}
N^{-\frac{n}{(n-1)p}+\varepsilon}
\left(\prod_{i=1}^n\|f_i\|_{q,\delta}\right)^{1/n}.
$$

The constant is independent of $\delta$, the ball and the functions. The norm on the ball uses Lebesgue measure without normalization by its volume.

## Depends on

- [Frequency caps for the truncated paraboloid](paraboloid-frequency-caps.md)
- [The decoupled $L^p$ norm for paraboloid frequency caps](paraboloid-decoupled-lp-norm.md)
- [Transverse caps on the truncated paraboloid](paraboloid-transverse-caps.md)
- [Transversal hypersurfaces and the multilinear extension operator](../oscillatory-integrals-and-restriction/transversal-multilinear-restriction-setup.md)

## Proof depends on

- Bourgain–Demeter, Section 6, proof of the second estimate of Proposition 6.2.

## Expansion

Resolve the proof of the second estimate of Proposition 6.2 and represent its individual dependencies. Its statement alone does not identify all proof steps.

## Sources

- J. Bourgain and C. Demeter, *The proof of the $\ell^2$ decoupling conjecture*, Annals of Mathematics **182** (2015), 351–389, Section 6, Proposition 6.2, second displayed estimate, [DOI: 10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9).
