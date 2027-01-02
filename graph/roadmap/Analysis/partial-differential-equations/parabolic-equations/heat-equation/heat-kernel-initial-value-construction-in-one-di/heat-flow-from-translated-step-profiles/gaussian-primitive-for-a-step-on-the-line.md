# Gaussian primitive for a step on the line

For diffusivity $k>0$ and $t>0$ let $G(x,t)=(4\pi kt)^{-1/2}\exp(-x^2/(4kt))$. The spatial primitive starting at the left end of the real line is

$$U(x,t)=\int_{-\infty}^x G(y,t)\,dy=\frac1{\sqrt\pi}\int_{-\infty}^{x/\sqrt{4kt}}e^{-s^2}\,ds.$$

It satisfies $U_t=kU_{xx}$. As $t\downarrow0$, $U(x,t)$ tends to $0$ for $x<0$ and to $1$ for $x>0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=112), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.1, (3.1.9)–(3.1.10) on p. 101 and Proposition 3.1.2 with (3.1.11)–(3.1.12), p. 102. The primitive in (3.1.11) uses a dummy spatial variable distinct from the upper endpoint.
