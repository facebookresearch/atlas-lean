# Geometric convergence of the trapezoidal rule for periodic analytic functions

Let $a > 0$ and $M \ge 0$, and let $f : \mathbb{R} \to \mathbb{R}$ be $1$-periodic, $f(x + 1) = f(x)$ for every real $x$. Suppose $f$ is the restriction to $\mathbb{R}$ of a function $F$ that is [holomorphic](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md) on the strip $S_a = \{z \in \mathbb{C} : |\operatorname{Im} z| < a\}$ and satisfies $|F(z)| \le M$ for every $z \in S_a$. Then for every integer $n \ge 1$ the [composite trapezoidal rule](trapezoidal-integral.md) with $n$ subintervals satisfies

$$\left| T_n(f; 0, 1) - \int_0^1 f(x)\, dx \right| \le \frac{2M}{e^{2\pi a n} - 1} .$$

Because $f(0) = f(1)$, here $T_n(f; 0, 1) = \frac1n \sum_{k=0}^{n-1} f(k/n)$. The function $F$ is itself $1$-periodic on $S_a$ ([periodicity of a holomorphic function on a strip](periodicity-of-a-holomorphic-function-on-a-strip.md)), so the bound on $F$ need only be checked on the region $0 \le \operatorname{Re} z \le 1$, $|\operatorname{Im} z| < a$, which is how Javed and Trefethen state it.

## Depends on

- [Composite trapezoidal rule](trapezoidal-integral.md)
- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Periodicity of a holomorphic function on a strip from the real line](periodicity-of-a-holomorphic-function-on-a-strip.md)
- [Trapezoidal error bound on an inner rectangle for a periodic integrand](trapezoidal-error-bound-on-an-inner-rectangle.md)

## Remarks

The source's claims beyond the statement above. The error is bounded by a geometrically decaying quantity of order $e^{-2\pi a n}$, whereas for a $C^2$ nonperiodic integrand on $[0,1]$ the accuracy of the composite rule is in general only $O(n^{-2})$ (Javed and Trefethen, Section 1, p. 1). Trefethen and Weideman also prove the bound by Fourier series and aliasing: the trapezoidal sum aliases the Fourier coefficients $c_k$ of $f$, so that the error is the sum of the $c_{jn}$ over $j \ne 0$, and $|c_k| \le M e^{-2\pi a |k|}$, which follows by shifting the interval of integration to $\operatorname{Im} z = \mp a'$ for $a' < a$ and letting $a' \to a$ (Section 3, (3.4)–(3.11), pp. 394–395, and (3.17)–(3.18), p. 397, stated there for period $2\pi$ and written here for period $1$).

## Related topics

- [Euler–Maclaurin formula](../../../asymptotic-analysis/euler-maclaurin-formula-and-bernoulli-kernels/euler-maclaurin-formula.md): the expansion of the trapezoidal error for nonperiodic integrands, whose terms vanish for periodic ones.
- [Convergence of Gaussian quadrature](../numerical-quadrature/convergence-of-gaussian-quadrature.md)
- [Contour error of the trapezoidal rule](contour-error-of-the-trapezoidal-rule/README.md)

## Sources

- M. Javed and L. N. Trefethen, A trapezoidal rule error bound unifying the Euler–Maclaurin formula and geometric convergence for periodic functions, *Proc. R. Soc. A* 470 (2014), 20130571, Section 1, (1.2), p. 1, and Section 3, Corollary 3.1 (Davis's theorem) with its proof from Theorem 2.1, p. 3; Section 4, the inward-edge qualification, p. 4, for the passage from inner rectangles to the full strip. <https://doi.org/10.1098/rspa.2013.0571>, author copy <https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_150.pdf>
- L. N. Trefethen and J. A. C. Weideman, The exponentially convergent trapezoidal rule, *SIAM Rev.* 56 (2014), 385–458, Section 3, (3.1)–(3.2), p. 394, and Theorem 3.2, p. 396, the same bound on $[0, 2\pi]$ as $|I_N - I| \le 4\pi M/(e^{aN} - 1)$ for a strip of half-width $a$, with its proof by residue calculus on rectangles of half-height $a' < a$, (3.19)–(3.23), pp. 397–398, and its form (3.24) for period $T$, $|I_N - I| \le 2TM/(e^{2\pi a N/T} - 1)$, p. 398, which for $T = 1$ is the bound above. <https://doi.org/10.1137/130932132>, author copy <https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf>
