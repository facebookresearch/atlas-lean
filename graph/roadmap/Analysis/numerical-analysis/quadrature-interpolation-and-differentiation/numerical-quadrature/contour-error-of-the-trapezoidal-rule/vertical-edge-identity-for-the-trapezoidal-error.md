# Vertical-edge identity for the trapezoidal error

Let $a > 0$ and let $F$ be [holomorphic](../../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md) on $S_a = \{z \in \mathbb{C} : |\operatorname{Im} z| < a\}$. Fix a real number $b$ with $0 < b < a$ and an integer $n \ge 1$. Let $\Gamma_L$ be the segment from $ib$ to $-ib$, and let $\Gamma_R$ be the segment from $1-ib$ to $1+ib$, oriented as edges of the positively oriented rectangle. With the [trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md) $S_n$, define the principal-value integrals

$$
I_L = \int_{\Gamma_L} F(z) S_n(z)\,dz,
\qquad
I_R = \int_{\Gamma_R} F(z) S_n(z)\,dz,
$$

at $z=0$ and $z=1$, respectively. Let $g : (-a,a) \to \mathbb{C}$ be the [endpoint-mismatch function](endpoint-mismatch-on-a-complex-strip.md), $g(y)=F(1+iy)-F(iy)$. Then

$$
I_L+I_R = i\,\operatorname{PV}\int_{-b}^{b} g(y) S_n(iy)\,dy,
$$

where $\operatorname{PV}$ denotes the principal value at $y=0$.

## Depends on

- [Trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md)
- [Endpoint mismatch on a complex strip](endpoint-mismatch-on-a-complex-strip.md)
- [Holomorphic function](../../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Exponential form of the trapezoidal contour error kernel](exponential-form-of-the-trapezoidal-contour-error-kernel.md)
- [Unit translation of the trapezoidal contour error kernel](unit-translation-of-the-trapezoidal-contour-error-kernel.md)
- [Oddness of the trapezoidal contour error kernel on the imaginary axis](oddness-of-the-trapezoidal-contour-error-kernel.md)

## Sources

- M. Javed and L. N. Trefethen, A trapezoidal rule error bound unifying the Euler–Maclaurin formula and geometric convergence for periodic functions, *Proc. R. Soc. A* 470 (2014), 20130571, Section 4, the inward-edge qualification, (4.9) and (4.12), pp. 4–5. <https://doi.org/10.1098/rspa.2013.0571>
