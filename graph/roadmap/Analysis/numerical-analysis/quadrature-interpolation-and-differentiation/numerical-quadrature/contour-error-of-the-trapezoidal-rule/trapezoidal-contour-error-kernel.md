# Trapezoidal contour error kernel

For an integer $n \ge 1$ and $z \in \mathbb{C}$ with $\operatorname{Im} z \ne 0$, define

$$
u(z) =
\begin{cases}
-\tfrac12, & \operatorname{Im} z > 0,\\
+\tfrac12, & \operatorname{Im} z < 0,
\end{cases}
\qquad
S_n(z) = \frac{1}{2i}\cot(\pi n z) - u(z),
$$

where $i$ is the imaginary unit. The domain of $u$ and $S_n$ excludes the real axis.

## Sources

- M. Javed and L. N. Trefethen, A trapezoidal rule error bound unifying the Euler–Maclaurin formula and geometric convergence for periodic functions, *Proc. R. Soc. A* 470 (2014), 20130571, Section 4, (4.3)–(4.4), p. 4. <https://doi.org/10.1098/rspa.2013.0571>
