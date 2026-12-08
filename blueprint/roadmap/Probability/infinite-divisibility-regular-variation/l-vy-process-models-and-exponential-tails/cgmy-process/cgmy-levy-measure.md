# CGMY Lévy measure

For parameters $C > 0$, $G > 0$, $M > 0$ and $Y < 2$, the *CGMY Lévy density* is

$$
k_{\mathrm{CGMY}}(x) =
\begin{cases}
C\,\dfrac{e^{-G|x|}}{|x|^{1+Y}}, & x < 0,\\[1.5ex]
C\,\dfrac{e^{-Mx}}{x^{1+Y}}, & x > 0,
\end{cases}
$$

and the CGMY Lévy measure is $\nu(dx) = k_{\mathrm{CGMY}}(x)\,dx$ on $\mathbb{R}\setminus\{0\}$. It is a Lévy measure:
$\int_{\mathbb{R}\setminus\{0\}}\min(1, x^2)\,\nu(dx) < \infty$, the condition $Y < 2$ giving integrability of $x^2$ near
$0$ and the exponential factors giving integrability away from $0$. A *CGMY process* is a [Lévy process](../../levy-processes-and-functional-limits/levy-process-definition.md) without Gaussian component whose [generating triplet](../../levy-processes-and-functional-limits/levy-khintchine-uniqueness-and-multivariate.md) has Lévy measure $\nu$; this page does not assert that
one exists.

## Depends on

- [Lévy process](../../levy-processes-and-functional-limits/levy-process-definition.md)
- [Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet](../../levy-processes-and-functional-limits/levy-khintchine-uniqueness-and-multivariate.md)

## Proof depends on

None. The page asserts only that $\nu$ is a Lévy measure, which is elementary: $x^2 \cdot x^{-1-Y}$ is integrable at $0$ for $Y < 2$, and the exponential factors with $G, M > 0$ make $\min(1, x^2)k_{\mathrm{CGMY}}$ integrable at infinity.

## Sources

- P. Carr, H. Geman, D. B. Madan and M. Yor, "The fine structure of asset returns: an empirical investigation", *The Journal of Business* 75(2):305–332, 2002, <https://doi.org/10.1086/338705>, Section II.B, density (7) and the sentence after it, which allows $C > 0$, $G \ge 0$, $M \ge 0$ and $Y < 2$ and attributes $Y < 2$ to the integrability of $x^2$ near zero. This page takes $G, M > 0$, the range on which $\nu$ is a Lévy measure for every $Y < 2$ (for $G = 0$ or $M = 0$ the tail integral is finite only when $Y > 0$).
