# Exponential form of the trapezoidal contour error kernel

For every integer $n \ge 1$ and every $z \in \mathbb{C}$ with $\operatorname{Im} z \ne 0$, the [trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md) satisfies

$$
S_n(z) =
\begin{cases}
\dfrac{1}{1 - e^{-2i\pi n z}}, & \operatorname{Im} z > 0,\\[1ex]
\dfrac{1}{e^{2i\pi n z} - 1}, & \operatorname{Im} z < 0.
\end{cases}
$$

## Depends on

- [Trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md)

## Proof depends on

- The algebraic simplification of the kernel in Javed–Trefethen, Section 4, (4.3)–(4.5), p. 4.

## Sources

- M. Javed and L. N. Trefethen, A trapezoidal rule error bound unifying the Euler–Maclaurin formula and geometric convergence for periodic functions, *Proc. R. Soc. A* 470 (2014), 20130571, Section 4, (4.5), p. 4. <https://doi.org/10.1098/rspa.2013.0571>
