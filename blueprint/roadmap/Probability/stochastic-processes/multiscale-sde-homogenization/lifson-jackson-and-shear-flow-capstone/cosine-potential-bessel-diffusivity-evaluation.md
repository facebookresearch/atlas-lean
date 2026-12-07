# Exact Bessel-function diffusivity for the cosine potential $V(y) = \cos(2\pi y)$

For the cosine potential $V(y) = A\cos(2\pi y)$ ($A \in \mathbb{R}$), the Lifson–Jackson integrals evaluate to the modified Bessel function $I_0(A)$, giving $D_{\mathrm{eff}} = I_0(A)^{-2}$ and, at unit amplitude $A = 1$, $D_{\mathrm{eff}} = I_0(1)^{-2} \approx 0.62386 < 1$.

Let $A \in \mathbb{R}$, let $V(y) = A\cos(2\pi y)$ on $\mathbb{T}^1$, and let $I_0(x) = \sum_{k=0}^\infty \frac{x^{2k}}{2^{2k}(k!)^2}$ denote the modified Bessel function of the first kind of order zero.

**Lemma (Cosine-potential effective diffusivity).** For every $A \in \mathbb{R}$,

$$
\int_0^1 e^{A\cos(2\pi y)}\, dy = \int_0^1 e^{-A\cos(2\pi y)}\, dy = I_0(A) \ge 1,
$$

so the homogenized effective diffusivity of $dX^\varepsilon_t = \frac{2\pi A}{\varepsilon}\sin(2\pi X^\varepsilon_t/\varepsilon)\,dt + \sqrt{2}\,dW_t$ is

$$
D_{\mathrm{eff}}(A) = \frac{1}{I_0(A)^2}.
$$

In particular, for $A = 1$ (where $V(y) = \cos(2\pi y)$),

$$
I_0(1) = \sum_{k=0}^\infty \frac{1}{4^k (k!)^2} \approx 1.266066, \qquad D_{\mathrm{eff}}(1) = \frac{1}{I_0(1)^2} \approx 0.62386 < 1.
$$

*Proof outline.* The half-period shift $y \mapsto y + 1/2$ maps $\cos(2\pi y)$ to $-\cos(2\pi y)$, proving equality of the two integrals. Expanding $e^{A\cos(2\pi y)} = \sum_{m=0}^\infty \frac{A^m}{m!} \cos^m(2\pi y)$ uniformly on $[0, 1]$ and integrating term-by-term uses $\int_0^1 \cos^{2k+1}(2\pi y)\,dy = 0$ and $\int_0^1 \cos^{2k}(2\pi y)\,dy = 2^{-2k}\binom{2k}{k} = \frac{(2k)!}{4^k (k!)^2}$, yielding $\sum_{k=0}^\infty \frac{A^{2k}}{4^k (k!)^2} = I_0(A)$.

## Depends on

- [Lifson–Jackson harmonic-mean formula for periodic diffusivity](lifson-jackson-harmonic-mean-diffusivity-formula.md)
- [Strict slowing of macroscopic diffusion by a non-constant periodic potential](strict-diffusivity-slowing-in-nonconstant-periodic-potentials.md)
- [Modified Bessel function of the first kind of order zero](../../../../Analysis/special-functions/elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i-zero.md)

## Proof depends on

- [Lifson–Jackson harmonic-mean formula for periodic diffusivity](lifson-jackson-harmonic-mean-diffusivity-formula.md)
- [Strict slowing of macroscopic diffusion by a non-constant periodic potential](strict-diffusivity-slowing-in-nonconstant-periodic-potentials.md)
- [Modified Bessel function of the first kind of order zero](../../../../Analysis/special-functions/elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i-zero.md)

## Sources

- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 13, Section 13.6.1, [Springer](https://doi.org/10.1007/978-0-387-73829-1).
- S. Lifson and J. L. Jackson, *On the Self-Diffusion of Ions in a Polyelectrolyte Solution*, J. Chem. Phys. 36 (1962), 2410–2414, [AIP](https://doi.org/10.1063/1.1732899).
