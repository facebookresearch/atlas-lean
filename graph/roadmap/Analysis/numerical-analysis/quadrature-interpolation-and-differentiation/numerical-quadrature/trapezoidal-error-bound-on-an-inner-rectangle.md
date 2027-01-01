# Trapezoidal error bound on an inner rectangle for a periodic integrand

Let $a > 0$ and $M \ge 0$, and let $F$ be [holomorphic](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md) on the strip $S_a = \{z \in \mathbb{C} : |\operatorname{Im} z| < a\}$, with $|F(z)| \le M$ and $F(z + 1) = F(z)$ for every $z \in S_a$, and with real-valued restriction $f : \mathbb{R} \to \mathbb{R}$. Then for every real number $b$ with $0 < b < a$ and every integer $n \ge 1$ the [composite trapezoidal rule](trapezoidal-integral.md) with $n$ subintervals satisfies

$$\left| T_n(f; 0, 1) - \int_0^1 f(x)\, dx \right| \le \frac{2M}{e^{2\pi b n} - 1} .$$

## Depends on

- [Composite trapezoidal rule](trapezoidal-integral.md)
- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Contour representation of the trapezoidal error](contour-error-of-the-trapezoidal-rule/contour-representation-of-the-trapezoidal-error.md)
- [Horizontal-edge bound for the trapezoidal error](contour-error-of-the-trapezoidal-rule/horizontal-edge-bound-for-the-trapezoidal-error.md)
- [Endpoint mismatch on a complex strip](contour-error-of-the-trapezoidal-rule/endpoint-mismatch-on-a-complex-strip.md)
- [Vertical-edge identity for the trapezoidal error](contour-error-of-the-trapezoidal-rule/vertical-edge-identity-for-the-trapezoidal-error.md)

## Sources

- M. Javed and L. N. Trefethen, A trapezoidal rule error bound unifying the Euler–Maclaurin formula and geometric convergence for periodic functions, *Proc. R. Soc. A* 470 (2014), 20130571, Section 4, the inward-edge qualification and (4.4)–(4.7), pp. 4–5, for the contour integral and the bound on the horizontal edges, and (4.9) and (4.12), p. 5, for the vertical edges; Section 3, proof of Corollary 3.1, p. 3, for the vanishing of the boundary terms when $f$ is periodic. <https://doi.org/10.1098/rspa.2013.0571>, author copy <https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_150.pdf>
- L. N. Trefethen and J. A. C. Weideman, The exponentially convergent trapezoidal rule, *SIAM Rev.* 56 (2014), 385–458, Section 3, proof of Theorem 3.2 by residue calculus, (3.19)–(3.23), pp. 397–398: the same argument for period $2\pi$ on a rectangle of half-height $a' < a$, whose vertical sides cancel by periodicity and whose horizontal sides are each bounded by $2\pi M/(e^{a'N} - 1)$. <https://doi.org/10.1137/130932132>, author copy <https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf>
