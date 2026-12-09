# Bourgain Fourier restriction norm space $X^{s,b}$

Bourgain's space $X^{s,b}$ weights the spacetime Fourier transform of a function by $\langle \xi \rangle^s$ in spatial frequency and $\langle \tau - h(\xi) \rangle^b$ in distance from the characteristic hypersurface $\tau = h(\xi)$.

Let $M$ denote either $\mathbb{R}^d$ (with dual $\widehat{M} = \mathbb{R}^d$ and Lebesgue measure) or the torus $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ (with dual $\widehat{M} = \mathbb{Z}^d$ and counting measure). Let $h : \widehat{M} \to \mathbb{R}$ be a continuous real-valued dispersion relation, such as $h(\xi) = -2\pi |\xi|^2$ for the Schrödinger equation $i\partial_t u + \Delta u = 0$ or $h(\xi) = 4\pi^2 \xi^3$ for the Airy and KdV equations $\partial_t u + \partial_x^3 u = 0$, using the spacetime Fourier transform

$$\widetilde{u}(\tau, \xi) = \int_{\mathbb{R}} \int_M u(t, x) e^{-2\pi i (t\tau + x \cdot \xi)}\,dx\,dt.$$

For real exponents $s, b \in \mathbb{R}$ and Japanese bracket $\langle y \rangle = (1 + |y|^2)^{1/2}$, the Bourgain space $X^{s,b}_{\tau = h(\xi)}(\mathbb{R} \times M)$ is the Hilbert space completion of $\mathcal{S}(\mathbb{R} \times M)$ with respect to the norm

$$\|u\|_{X^{s,b}} = \left( \int_{\mathbb{R}} \int_{\widehat{M}} \langle \xi \rangle^{2s} \langle \tau - h(\xi) \rangle^{2b} |\widetilde{u}(\tau, \xi)|^2\,d\xi\,d\tau \right)^{1/2}.$$

For any nonempty open or closed time interval $I \subseteq \mathbb{R}$, the time-restricted space $X^{s,b}(I)$ consists of restrictions $u|_I$ of elements of $X^{s,b}(\mathbb{R} \times M)$, endowed with the quotient norm

$$\|u\|_{X^{s,b}(I)} = \inf \left\{ \|v\|_{X^{s,b}(\mathbb{R} \times M)} : v \in X^{s,b}(\mathbb{R} \times M),\ v|_I = u \right\}.$$

## Depends on

- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)

## Proof depends on

None.

## Sources

- J. Bourgain, *Fourier transform restriction phenomena for certain lattice subsets and applications to nonlinear evolution equations, Part I: Schrödinger equations*, Geom. Funct. Anal. 3(2) (1993), 107–156, [DOI: 10.1007/bf01896020](https://doi.org/10.1007/bf01896020).
- T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, AMS CBMS 106 (2006), §2.6, [DOI: 10.1090/cbms/106](https://doi.org/10.1090/cbms/106).
