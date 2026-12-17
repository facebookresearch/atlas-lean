# Geometric convergence of the trapezoidal rule for periodic analytic functions

Let $a > 0$ and $M \ge 0$, and let $f : \mathbb{R} \to \mathbb{R}$ be $1$-periodic, $f(x + 1) = f(x)$ for every real $x$. Suppose $f$ is the restriction to $\mathbb{R}$ of a function $F$ that is holomorphic on the strip $S_a = \{z \in \mathbb{C} : |\operatorname{Im} z| < a\}$ and satisfies $|F(z)| \le M$ for every $z \in S_a$. Then for every integer $n \ge 1$ the [composite trapezoidal rule](trapezoidal-integral.md) with $n$ subintervals satisfies

$$\left| T_n(f; 0, 1) - \int_0^1 f(x)\, dx \right| \le \frac{2M}{e^{2\pi a n} - 1} .$$

Because $f(0) = f(1)$, here $T_n(f; 0, 1) = \frac1n \sum_{k=0}^{n-1} f(k/n)$. The function $F$ is itself $1$-periodic on $S_a$, since $F(z + 1) - F(z)$ is holomorphic on $S_a$ and vanishes on $\mathbb{R}$, so the bound on $F$ need only be checked on the region $0 \le \operatorname{Re} z \le 1$, $|\operatorname{Im} z| < a$, which is how the source states it. So the error decreases geometrically, like $e^{-2\pi a n}$, whereas for a smooth nonperiodic integrand the error of the composite rule is in general only of order $n^{-2}$.

The source derives the bound from a contour integral of $F(z)$ times $\tfrac{1}{2i}\cot(\pi n z)$ around the rectangle with corners $\pm ia$ and $1 \pm ia$. An equivalent route, the proof of Theorem 3.2 by Fourier series and aliasing in Trefethen and Weideman (cited below), uses Fourier series: the Fourier series of $f$ converges absolutely and uniformly, the Fourier coefficients $c_k = \int_0^1 f(x) e^{-2\pi i k x}\, dx$ satisfy $|c_k| \le M e^{-2\pi a |k|}$ (shift the contour of integration to $\operatorname{Im} z = \mp a'$ for $a' < a$ and let $a' \to a$), the trapezoidal sum aliases the coefficients, $T_n(f; 0, 1) - \int_0^1 f = \sum_{j \ne 0} c_{jn}$, and summing the geometric series gives the bound.

## Depends on

- [Composite trapezoidal rule](trapezoidal-integral.md)

## Expansion

The prerequisites of the proof are not yet pages. A good expansion adds:

- the decay bound $|c_k| \le M e^{-2\pi a |k|}$ for the Fourier coefficients of a $1$-periodic function holomorphic and bounded by $M$ on $S_a$ (from Cauchy's integral theorem on a rectangle and periodicity; Trefethen–Weideman (3.18));
- the absolute and uniform convergence of the Fourier series of such a function (Trefethen–Weideman (3.4)–(3.5)) and the aliasing identity $\frac1n \sum_{k=0}^{n-1} f(k/n) = \sum_{j \in \mathbb{Z}} c_{jn}$ (Trefethen–Weideman (3.17), which in their normalization reads $I_N - I = 2\pi \sum_{j \ge 1}(c_{jN} + c_{-jN})$);

and then lists them under `## Proof depends on` here, removing `not_ready`. Alternatively, a page for the residue theorem on a rectangle supports the contour proof of the source.

## Related topics

- [Euler–Maclaurin formula](../../../asymptotic-analysis/euler-maclaurin-formula.md): the expansion of the trapezoidal error for nonperiodic integrands, whose terms vanish for periodic ones.
- [Convergence of Gaussian quadrature](../numerical-quadrature/convergence-of-gaussian-quadrature.md)

## Sources

- M. Javed and L. N. Trefethen, A trapezoidal rule error bound unifying the Euler–Maclaurin formula and geometric convergence for periodic functions, *Proc. R. Soc. A* 470 (2014), 20130571, Section 1, (1.2), and Section 3, Corollary 3.1 (Davis's theorem) with its proof from Theorem 2.1. <https://doi.org/10.1098/rspa.2013.0571>, author copy <https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_150.pdf>
- L. N. Trefethen and J. A. C. Weideman, The exponentially convergent trapezoidal rule, *SIAM Rev.* 56 (2014), 385–458, Section 3, (3.1)–(3.2) and Theorem 3.2, the same bound on $[0, 2\pi]$ as $|I_N - I| \le 4\pi M/(e^{aN} - 1)$ for a strip of half-width $a$, with its proof by Fourier series and aliasing, (3.4)–(3.5), (3.17) and (3.18). <https://doi.org/10.1137/130932132>, author copy <https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf>
