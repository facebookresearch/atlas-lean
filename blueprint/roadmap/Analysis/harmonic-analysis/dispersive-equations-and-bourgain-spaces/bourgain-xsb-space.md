# Bourgain Fourier restriction norm space $X^{s,b}$

Bourgain's space `$X^{s,b}$` weights the spacetime Fourier transform of a function by `$\langle \xi \rangle^s$` in spatial frequency and `$\langle \tau - h(\xi) \rangle^b$` in distance from the characteristic hypersurface `$\tau = h(\xi)$`.

Let `$M$` denote either `$\mathbb{R}^d$` (with dual `$\widehat{M} = \mathbb{R}^d$` and Lebesgue measure) or the torus `$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$` (with dual `$\widehat{M} = \mathbb{Z}^d$` and counting measure). Let `$h : \widehat{M} \to \mathbb{R}$` be a continuous real-valued dispersion relation, such as `$h(\xi) = -2\pi |\xi|^2$` for the Schrödinger equation `$i\partial_t u + \Delta u = 0$` or `$h(\xi) = 4\pi^2 \xi^3$` for the Airy and KdV equations `$\partial_t u + \partial_x^3 u = 0$`, using the spacetime Fourier transform

$$\widetilde{u}(\tau, \xi) = \int_{\mathbb{R}} \int_M u(t, x) e^{-2\pi i (t\tau + x \cdot \xi)}\,dx\,dt.$$

The Euclidean Schwartz core is identified with Schwartz functions on `$\mathbb{R}^{d+1}$`. On the unit torus, the core consists of spatial periodizations
$$u(t,x)=\sum_{n\in\mathbb{Z}^d}U(t,\bar x+n),\qquad U\in\mathcal S(\mathbb{R}^{d+1}),$$
where `$\bar x$` is any representative of `$x$`. Its spacetime transform is the time Fourier transform of its normalized unit-torus spatial Fourier coefficients.

For real exponents `$s, b \in \mathbb{R}$` and Japanese bracket `$\langle y \rangle = (1 + |y|^2)^{1/2}$`, use the finite-norm core
$$\mathcal S_{\mathrm{fin}}=\left\{u\in\mathcal S(\mathbb R\times M):
\langle\xi\rangle^s\langle\tau-h(\xi)\rangle^b\widetilde u(\tau,\xi)
\in L^2(\mathbb R\times\widehat M)\right\}.$$
The Bourgain space `$X^{s,b}_{\tau = h(\xi)}(\mathbb{R} \times M)$` is the Hilbert space completion of this core with respect to the norm

$$\|u\|_{X^{s,b}} = \left( \int_{\mathbb{R}} \int_{\widehat{M}} \langle \xi \rangle^{2s} \langle \tau - h(\xi) \rangle^{2b} |\widetilde{u}(\tau, \xi)|^2\,d\xi\,d\tau \right)^{1/2}.$$

The completion is realized as the closed linear span of the weighted Fourier image of the finite-norm core in `$L^2(\mathbb R\times\widehat M)$`, with its inherited Hilbert norm. The finite-norm condition is explicit because continuity of `$h$` alone does not ensure finiteness for every Schwartz function.

For any nonempty open or closed time interval `$I \subseteq \mathbb{R}$`, including a closed singleton, define
$$N_I=\overline{\operatorname{span}\{u\in\mathcal S_{\mathrm{fin}}:u(t,x)=0
\text{ for every }t\in I,\ x\in M\}}^{\,X^{s,b}}.$$
Use the completed quotient restriction convention `$v|_I=v+N_I$`. The time-restricted space `$X^{s,b}(I)$` consists of these restrictions of global elements and is endowed with the quotient norm

$$\|u\|_{X^{s,b}(I)} = \inf \left\{ \|v\|_{X^{s,b}(\mathbb{R} \times M)} : v \in X^{s,b}(\mathbb{R} \times M),\ v|_I = u \right\}.$$

This convention defines restriction through completion of core restrictions without assigning pointwise values to arbitrary completed elements.

## Expansion

Statement prerequisites:

- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)

## Sources

- J. Bourgain, *Fourier transform restriction phenomena for certain lattice subsets and applications to nonlinear evolution equations, Part I: Schrödinger equations*, Geom. Funct. Anal. 3(2) (1993), 107–156, [DOI: 10.1007/bf01896020](https://doi.org/10.1007/bf01896020).
- T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, AMS CBMS 106 (2006), §2.6, [DOI: 10.1090/cbms/106](https://doi.org/10.1090/cbms/106).
