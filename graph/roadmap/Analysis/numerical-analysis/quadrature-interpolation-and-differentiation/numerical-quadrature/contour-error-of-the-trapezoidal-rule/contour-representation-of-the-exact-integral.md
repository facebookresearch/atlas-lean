# Contour representation of the exact integral

**Lemma (Javed–Trefethen, Section 4, (4.2)–(4.3)).** Let $a>0$, let $F$ be holomorphic on $\{z\in\mathbb C:|\operatorname{Im}z|<a\}$, and suppose its restriction $f$ to the real axis is real-valued. For $0<b<a$, let $\Gamma_b$ be the positively oriented boundary of the rectangle with vertices $-ib$, $1-ib$, $1+ib$, and $ib$. Let $u(z)=-1/2$ for $\operatorname{Im}z>0$ and $u(z)=1/2$ for $\operatorname{Im}z<0$. Then

$$
\int_0^1 f(x)\,dx=\int_{\Gamma_b}F(z)u(z)\,dz.
$$

Split each vertical edge at its real-axis crossing; no value of $u$ at the crossing is needed. The lower boundary path runs from $0$ to $1$ and the upper one from $1$ to $0$. Deforming each path to the real segment with its orientation unchanged shows that, after multiplication by its value of $u$, each contributes half the real integral.

## Depends on

- [Holomorphic function](../../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md)

## Proof depends on

- [Cauchy–Goursat theorem for rectangles](../../../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/boundary-integral-eq-zero.md)

## Sources

- M. Javed and L. N. Trefethen, A trapezoidal rule error bound unifying the Euler–Maclaurin formula and geometric convergence for periodic functions, *Proc. R. Soc. A* 470 (2014), 20130571, Section 4, (4.2)–(4.3), p. 4. <https://doi.org/10.1098/rspa.2013.0571> [Oxford manuscript](https://ora.ox.ac.uk/objects/uuid:c3ba1276-d306-4497-beb5-b197132c71bb/files/mb1f9ca604ac6e898ca4226f43381f7d7): Section 4, (15)–(16) and the following contour deformation, p. 6.
