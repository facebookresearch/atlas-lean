# Activity and variation of the CGMY process

Let $C > 0$, $G > 0$, $M > 0$ and $Y < 2$, and let $\nu$ be the [CGMY Lévy measure](cgmy-levy-measure.md). Then:

1. **Activity.** $\nu(\mathbb{R}\setminus\{0\}) < \infty$ if and only if $Y < 0$ (finite activity for $Y < 0$, infinite activity for
   $0 \le Y < 2$, in the source's terminology).
2. **Variation.** $\int_{\mathbb{R}\setminus\{0\}}\min(1, |x|)\,\nu(dx) < \infty$ for $Y < 1$ (finite variation, in the source's
   terminology), and this integral is infinite for $1 \le Y < 2$ (infinite variation).

## Depends on

- [CGMY Lévy measure](cgmy-levy-measure.md)

## Proof depends on

None. Near $0$ the density is $Cx^{-1-Y}$ times a factor tending to $1$, and $\int_0^1 x^{-1-Y}\,dx < \infty$ exactly when $Y < 0$, while $\int_0^1 x\cdot x^{-1-Y}\,dx < \infty$ exactly when $Y < 1$; away from $0$ the exponential factors with $G, M > 0$ make both integrals finite.

## Sources

- P. Carr, H. Geman, D. B. Madan and M. Yor, "The fine structure of asset returns: an empirical investigation", *The Journal of Business* 75(2):305–332, 2002, <https://doi.org/10.1086/338705>, Theorem 2 and its proof, and Table 1 (finite activity for $Y < 0$, infinite activity for $Y > 0$, finite variation for $Y < 1$, infinite variation for $Y > 1$); for $Y = 0$, the variance gamma case in Section II.A, whose Lévy measure integrates to infinity while $|x|$ is integrable against it. The source leaves $Y = 1$ out; there $\int_0^1 x\cdot Cx^{-2}e^{-Mx}\,dx = \infty$, so the variation is infinite, which this page includes.
