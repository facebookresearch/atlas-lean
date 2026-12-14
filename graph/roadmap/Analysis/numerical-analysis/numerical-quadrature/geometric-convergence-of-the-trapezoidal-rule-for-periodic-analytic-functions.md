# Geometric convergence of the trapezoidal rule for periodic analytic functions

Let $a > 0$ and $M \ge 0$, and let $f : \mathbb{R} \to \mathbb{R}$ be $1$-periodic, $f(x + 1) = f(x)$ for every real $x$. Suppose $f$ is the restriction to $\mathbb{R}$ of a function $F$ that is holomorphic on the strip $S_a = \{z \in \mathbb{C} : |\operatorname{Im} z| < a\}$ and satisfies $|F(z)| \le M$ for every $z \in S_a$. Then for every integer $n \ge 1$ the [composite trapezoidal rule](trapezoidal-integral.md) with $n$ subintervals satisfies

$$\left| T_n(f; 0, 1) - \int_0^1 f(x)\, dx \right| \le \frac{2M}{e^{2\pi a n} - 1} .$$

Because $f(0) = f(1)$, here $T_n(f; 0, 1) = \frac1n \sum_{k=0}^{n-1} f(k/n)$. The function $F$ is itself $1$-periodic on $S_a$, since $F(z + 1) - F(z)$ is holomorphic on $S_a$ and vanishes on $\mathbb{R}$, so the bound on $F$ need only be checked on the region $0 \le \operatorname{Re} z \le 1$, $|\operatorname{Im} z| < a$, which is how the source states it. So the error decreases geometrically, like $e^{-2\pi a n}$, whereas for a smooth nonperiodic integrand the error of the composite rule is in general only of order $n^{-2}$.

The source derives the bound from a contour integral of $F(z)$ times $\tfrac{1}{2i}\cot(\pi n z)$ around the rectangle with corners $\pm ia$ and $1 \pm ia$. An equivalent route, the proof of Theorem 3.2 by Fourier series and aliasing in Trefethen and Weideman (cited below), uses Fourier series: the Fourier series of $f$ converges absolutely and uniformly, the Fourier coefficients $c_k = \int_0^1 f(x) e^{-2\pi i k x}\, dx$ satisfy $|c_k| \le M e^{-2\pi a |k|}$ (shift the contour of integration to $\operatorname{Im} z = \mp a'$ for $a' < a$ and let $a' \to a$), the trapezoidal sum aliases the coefficients, $T_n(f; 0, 1) - \int_0^1 f = \sum_{j \ne 0} c_{jn}$, and summing the geometric series gives the bound.

## Depends on

- [Composite trapezoidal rule](trapezoidal-integral.md)

## Proof depends on

- [Trapezoidal contour error kernel](contour-error-of-the-trapezoidal-rule/trapezoidal-contour-error-kernel.md)
- [Exponential form of the trapezoidal contour error kernel](contour-error-of-the-trapezoidal-rule/exponential-form-of-the-trapezoidal-contour-error-kernel.md)
- [Contour representation of the trapezoidal error](contour-error-of-the-trapezoidal-rule/contour-representation-of-the-trapezoidal-error.md)
- [Horizontal-edge bound for the trapezoidal error](contour-error-of-the-trapezoidal-rule/horizontal-edge-bound-for-the-trapezoidal-error.md)
- [Endpoint mismatch on a complex strip](contour-error-of-the-trapezoidal-rule/endpoint-mismatch-on-a-complex-strip.md)
- [Vertical-edge identity for the trapezoidal error](contour-error-of-the-trapezoidal-rule/vertical-edge-identity-for-the-trapezoidal-error.md)

## Expansion

The contour route has prerequisite pages for the kernel, the error representation, the horizontal-edge bound and the vertical-edge identity. The following steps require pages:

- the identity theorem used to deduce $F(z+1)=F(z)$ throughout $S_a$ from the periodicity of its restriction to the real axis;
- residue calculus on a rectangle with principal-value endpoint half weights, used in Javed–Trefethen, Section 4, (4.1), p. 4, beyond the [residue theorem for a simple closed curve](../../complex-analysis/cauchy-theory/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md);
- contour deformation in the upper and lower halves of the rectangle, used in Javed–Trefethen, Section 4, (4.2)–(4.3), p. 4, from the [Cauchy–Goursat theorem for rectangles](../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/boundary-integral-eq-zero.md);
- the kernel's $1$-periodicity stated immediately before Javed–Trefethen (4.12), p. 5, and the cancellation of the vertical-edge contribution when $F$ is $1$-periodic, using (4.9) and (4.12);
- the inward-edge limiting argument for a function bounded on an open strip: apply the rectangle formulas at heights $\pm b$ for $0<b<a$ and let $b\to a$, as described at the start of Javed–Trefethen, Section 4, p. 4.

The Fourier-series route also requires pages for the coefficient bound $|c_k|\le M e^{-2\pi a|k|}$, absolute and uniform convergence, and aliasing. Their cited locators are Trefethen–Weideman (3.18), (3.4)–(3.5) and (3.17), respectively. The comparison with the $n^{-2}$ error for smooth nonperiodic integrands also requires a prerequisite page.

## Related topics

- [Euler–Maclaurin formula](../../asymptotic-analysis/euler-maclaurin-formula.md): the expansion of the trapezoidal error for nonperiodic integrands, whose terms vanish for periodic ones.
- [Convergence of Gaussian quadrature](../numerical-quadrature/convergence-of-gaussian-quadrature.md)

## Sources

- M. Javed and L. N. Trefethen, A trapezoidal rule error bound unifying the Euler–Maclaurin formula and geometric convergence for periodic functions, *Proc. R. Soc. A* 470 (2014), 20130571, Section 1, (1.2), and Section 3, Corollary 3.1 (Davis's theorem) with its proof from Theorem 2.1. <https://doi.org/10.1098/rspa.2013.0571>, author copy <https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_150.pdf>
- L. N. Trefethen and J. A. C. Weideman, The exponentially convergent trapezoidal rule, *SIAM Rev.* 56 (2014), 385–458, Section 3, (3.1)–(3.2) and Theorem 3.2, the same bound on $[0, 2\pi]$ as $|I_N - I| \le 4\pi M/(e^{aN} - 1)$ for a strip of half-width $a$, with its proof by Fourier series and aliasing, (3.4)–(3.5), (3.17) and (3.18). <https://doi.org/10.1137/130932132>, author copy <https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf>
