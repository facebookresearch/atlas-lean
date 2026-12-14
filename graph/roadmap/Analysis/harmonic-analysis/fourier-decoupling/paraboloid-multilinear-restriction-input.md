# Multilinear restriction for Fourier support near transverse paraboloid caps

Let $n\ge 2$, $0<\delta\le 1/2$, $N=\delta^{-1}$, $0<\nu\le 1$, and $\varepsilon>0$. Let $\tau_1,\ldots,\tau_n$ be [$\nu$-transverse caps](paraboloid-transverse-caps.md) on $P^{n-1}$. Let $f_i\in L^2(\mathbb R^n)$ have Fourier support in the $\delta$-neighborhood of $\tau_i$, for $1\le i\le n$.

For every Euclidean ball $B_N\subset\mathbb R^n$ of radius $N$,

$$
\left\|
\left(\prod_{i=1}^n|f_i|\right)^{1/n}
\right\|_{L^{2n/(n-1)}(B_N)}
\le
C_{\varepsilon,\nu,n}
N^{-1/2+\varepsilon}
\left(\prod_{i=1}^n\|f_i\|_{L^2(\mathbb R^n)}\right)^{1/n}.
$$

The constant is independent of $\delta$, the ball and the functions. The norm on the ball uses Lebesgue measure without normalization by its volume.

## Depends on

- [Frequency caps for the truncated paraboloid](paraboloid-frequency-caps.md)
- [Transverse caps on the truncated paraboloid](paraboloid-transverse-caps.md)
- [Transversal hypersurfaces and the multilinear extension operator](../oscillatory-integrals-and-restriction/transversal-multilinear-restriction-setup.md)

## Proof depends on

- [Bennett–Carbery–Tao multilinear Fourier restriction theorem](../oscillatory-integrals-and-restriction/bennett-carbery-tao-multilinear-restriction.md)

## Expansion

Resolve the Bennett–Carbery–Tao restriction result cited in Section 6 and the passage to the Fourier-neighborhood formulation of Theorem 6.1. The citation does not supply these proof dependencies.

## Sources

- J. Bourgain and C. Demeter, *The proof of the $\ell^2$ decoupling conjecture*, Annals of Mathematics **182** (2015), 351–389, Section 6, Theorem 6.1, [DOI: 10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9).
