# Dirichlet traces on a horizontal strip

Fix $b>0$. The strip is the planar domain $S_b=\{(x,y):x\in\mathbb R,\ 0<y<b\}$. Its Dirichlet problem asks for a harmonic function in $S_b$ with prescribed boundary values $g$ on the lower line and $h$ on the upper line:

$$u_{xx}+u_{yy}=0,\qquad u(x,0)=g(x),\quad u(x,b)=h(x).$$

These values are traces from inside the strip. The tangential transform acts in $x$, leaving $y$ unchanged. For an integrable slice the convention is $U(\xi,y)=(2\pi)^{-1}\int_{\mathbb R}u(x,y)e^{-ix\xi}\,dx$; write $G(\xi)$ and $H(\xi)$ for the lower and upper transforms in the same convention. When the tangential transforms and boundary traces are defined and commute, the transformed boundary conditions are $U(\xi,0)=G(\xi)$ and $U(\xi,b)=H(\xi)$.

## Depends on

- [The Euclidean plane](../../harmonic-extension-to-a-half-space/r2.md)
- [Is Harmonic On](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Fourier transform in angular frequency](../../../harmonic-analysis/wavelets/wavelet-scattering-transform/angular-fourier.md): the same angular frequency, with the additional forward factor $1/(2\pi)$ used here.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=212), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3.5, (5.3.26)–(5.3.30), p. 202; §5.1.2, Definition 5.1.1(a), (FT), p. 177.
