# Two-trace Fourier formula for the strip

For a strip of width $b>0$, let $G(\xi),H(\xi)$ be the lower and upper tangential Dirichlet data. For $0\le y\le b$ and $k=|\xi|>0$, the height mode interpolating the two data is

$$U(\xi,y)=\frac{\sinh(k(b-y))}{\sinh(kb)}G(\xi)+\frac{\sinh(ky)}{\sinh(kb)}H(\xi).$$

At $\xi=0$ the fractions are not literal quotients: their continuous values as functions of $k$ are $(b-y)/b$ and $y/b$. With zero-frequency data $G(0),H(0)$ these weights give the affine solution of $U''=0$ in the height variable.

## Depends on

- [Dirichlet traces on a horizontal strip](dirichlet-traces-on-a-horizontal-strip.md)

## Proof depends on

- [Matching exponential modes at the two strip boundaries](matching-exponential-modes-at-the-two-strip-boundaries.md)
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md): the first-order term at zero gives $\sinh t/t\to1$ for the removable limits.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=212), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3.5, (5.3.26)–(5.3.31), p. 202 (two nonzero-frequency weights); zero-frequency height equation from (5.3.15), p. 200, and affine solutions of the zero-parameter equation in §4.1, p. 129.
