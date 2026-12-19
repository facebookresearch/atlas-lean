# The large and small arcs of the Nyquist contour

Let $L = n/d$ be a proper rational function with real coefficients and coprime $n$, $d$, with $d + n$ not identically zero (equivalently, $1 + L \not\equiv 0$), and let $L(\infty) = \lim_{|s| \to \infty} L(s)$, which exists because $L$ is proper.

**The Nyquist D contour.** For $R > 0$ and $r > 0$, the contour runs up the imaginary axis from $-iR$ to $iR$, passing each imaginary-axis pole of $L$ along a small semicircle of radius $r$ to its right, and is closed by the half-circle $\{Re^{i\theta} : |\theta| \le \pi/2\}$.

1. **Large arc.** If $L(s) \to 0$ as $|s| \to \infty$, the arc at infinity maps to the origin.
2. **Counting.** For $R$ large enough and $r$ small enough, the contour encloses all open-loop right half-plane poles, that is, all poles of $L$ in the open right half-plane.

## Expansion

- Show that $L(Re^{i\theta}) \to L(\infty)$ uniformly in $\theta$ as $R \to \infty$; that near an imaginary-axis pole of order $k$ the net change of the argument of $L$ along a small indentation tends to $-k\pi$; and that for every large $R$ and small enough indentations the poles of $L$ and the zeros of $1 + L$ inside the indented contour are exactly those in the open right half-plane (derived; not stated in the cited sources).

## Background

- [Argument principle on a piecewise-smooth Jordan contour](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-on-a-piecewise-smooth-jordan-contour.md): the counting formula applied on the Nyquist contour

## Sources

- K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and Engineers*, 2nd ed., Princeton University Press, 2021; electronic edition v3.0i (3 October 2018), <http://www.cds.caltech.edu/~murray/books/AM08/pdf/fbs-public_03Oct18.pdf>, Section 10.2: the Nyquist "D contour" and Figure 10.4, and the remark that the portion of the contour "at infinity" maps to the origin when $L(s)$ goes to zero as $s$ gets large (p. 10-5); the choice of $R$ large enough and $r$ small enough that all open-loop right half-plane poles are enclosed (p. 10-14). fbsbook.org now serves v3.1.5 (24 July 2020), with the same locators.
