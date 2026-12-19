# Contour representation of the trapezoidal error

Let $a > 0$ and let $F$ be [holomorphic](../../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md) on $S_a = \{z \in \mathbb{C} : |\operatorname{Im} z| < a\}$, with real-valued restriction $f : \mathbb{R} \to \mathbb{R}$. Fix a real number $b$ with $0 < b < a$ and an integer $n \ge 1$. Let $\Gamma_b$ be the positively oriented boundary of the rectangle with corners $-ib$, $1-ib$, $1+ib$ and $ib$. Then the [composite trapezoidal rule](../trapezoidal-integral.md) satisfies

$$
T_n(f; 0, 1) - \int_0^1 f(x)\,dx
= \int_{\Gamma_b} F(z) S_n(z)\,dz,
$$

where $S_n$ is the [trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md). The integrals on the left and right vertical edges are taken in the principal value sense at $z=0$ and $z=1$, respectively.

## Depends on

- [Composite trapezoidal rule](../trapezoidal-integral.md)
- [Trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md)
- [Holomorphic function](../../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Residue theorem for a simple closed curve](../../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md)
- [Cauchy–Goursat theorem for rectangles](../../../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/boundary-integral-eq-zero.md)

## Expansion

- Prove that $T_n(f;0,1)=\int_{\Gamma_b}F(z)\,(2i)^{-1}\cot(\pi n z)\,dz$, with the integrals over the left and right vertical edges taken in the principal value sense at $z=0$ and $z=1$ (Javed–Trefethen, Section 4, (4.1)).
- Prove that $\int_0^1 f(x)\,dx=\int_{\Gamma_b}F(z)\,u(z)\,dz$, with $u$ as in the [trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md) (Javed–Trefethen, Section 4, (4.2)–(4.3)).

## Sources

- M. Javed and L. N. Trefethen, A trapezoidal rule error bound unifying the Euler–Maclaurin formula and geometric convergence for periodic functions, *Proc. R. Soc. A* 470 (2014), 20130571, Section 1, (1.1)–(1.2), p. 1, and Section 4, the inward-edge qualification and (4.1)–(4.4), p. 4. <https://doi.org/10.1098/rspa.2013.0571>
