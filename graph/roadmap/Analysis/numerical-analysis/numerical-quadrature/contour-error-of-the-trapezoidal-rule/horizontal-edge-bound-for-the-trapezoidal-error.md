# Horizontal-edge bound for the trapezoidal error

Let $a > 0$ and $M \ge 0$, and let $F$ be holomorphic on $S_a = \{z \in \mathbb{C} : |\operatorname{Im} z| < a\}$ with $|F(z)| \le M$ for every $z \in S_a$. Fix a real number $b$ with $0 < b < a$ and an integer $n \ge 1$. Let $\Gamma_T$ be the segment from $1+ib$ to $ib$, and let $\Gamma_B$ be the segment from $-ib$ to $1-ib$, oriented as edges of the positively oriented rectangle. Define

$$
I_T = \int_{\Gamma_T} F(z) S_n(z)\,dz,
\qquad
I_B = \int_{\Gamma_B} F(z) S_n(z)\,dz,
\qquad
E_{\mathrm{interior}} = I_T + I_B,
$$

where $S_n$ is the [trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md). Then

$$
|E_{\mathrm{interior}}| \le \frac{2M}{e^{2\pi b n}-1}.
$$

## Depends on

- [Trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md)
- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Exponential form of the trapezoidal contour error kernel](exponential-form-of-the-trapezoidal-contour-error-kernel.md)
- The top- and bottom-edge estimates immediately preceding (4.7) in Javed–Trefethen, Section 4, pp. 4–5.

## Sources

- M. Javed and L. N. Trefethen, A trapezoidal rule error bound unifying the Euler–Maclaurin formula and geometric convergence for periodic functions, *Proc. R. Soc. A* 470 (2014), 20130571, Section 2, (2.5), p. 2, and Section 4, the inward-edge qualification and (4.4)–(4.7), pp. 4–5. <https://doi.org/10.1098/rspa.2013.0571>
