# The unique fourth-order mesh ratio for the explicit periodic heat scheme

Let $u_t=\kappa u_{xx}$ with $\kappa>0$, and let $u$ be a smooth real $2\pi$-periodic solution on $0\le t\le T$, $T>0$. On $N\ge2$ equally spaced points take $h=2\pi/N$, $x_j=jh$, $\tau=rh^2/\kappa$, and $t_n=n\tau$. Start the explicit scheme from the exact samples $U_j^0=u(x_j,0)$ and update with periodic indices by

$$
 U_j^{n+1}=rU_{j-1}^n+(1-2r)U_j^n+rU_{j+1}^n.
$$

At $r=1/6$, putting $M_6=\max_{x,\,0\le t\le T}|\partial_x^6u(x,t)|$, one has the uniform grid error bound

$$
 \max_j |U_j^n-u(x_j,t_n)|\le \frac{\kappa t_n}{135}\,M_6 h^4\qquad(0\le t_n\le T).
$$

Among fixed stable ratios $0<r\le1/2$, only $r=1/6$ gives fourth-order convergence in $h$ for all such solutions. The order four, not necessarily the upper-bound constant, is sharp. In fact let $u(x,t)=e^{-\kappa t}\cos x$, fix $t_*\in(0,T]$, and set $n=\lfloor t_*/\tau\rfloor$. At $x_0=0$ the signed error at the **actual grid time** satisfies

$$
 \begin{aligned}
 \lim_{N\to\infty}\frac{U_0^n-e^{-\kappa t_n}}{h^2}
    &=\kappa t_*e^{-\kappa t_*}\frac{1-6r}{12} &&(r\ne1/6),\\
 \lim_{N\to\infty}\frac{U_0^n-e^{-\kappa t_n}}{h^4}
    &=\frac{\kappa t_*e^{-\kappa t_*}}{540} &&(r=1/6).
 \end{aligned}
$$

## Depends on

- [Forward-time central-space (FTCS) scheme for the periodic 1D heat equation](periodic-1d-heat-ftcs-scheme.md)

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Exact Fourier amplification factor and L²/L∞ stability of periodic 1D FTCS](ftcs-heat-fourier-amplification-and-stability.md)

## Related topics

- [Local truncation error and Lax–Richtmyer convergence of periodic 1D FTCS](ftcs-heat-consistency-and-lax-richtmyer-convergence.md): gives the general consistency and convergence estimate in terms of the time step and squared spatial step, without resolving their cancellation.

## Expansion

A good expansion links:

- a page expanding the local truncation error of the explicit periodic heat scheme to order $h^6$, whose $h^4$ coefficient is $(r^2/2-r/12)\,\partial_x^4u$; for positive $r$ its scalar prefactor $r^2/2-r/12$ vanishes exactly at $r=1/6$;
- [Exact Fourier amplification factor and L²/L∞ stability of periodic 1D FTCS](ftcs-heat-fourier-amplification-and-stability.md), for the maximum-norm stability and the exact action of the scheme on the cosine mode;
- [Local truncation error and Lax–Richtmyer convergence of periodic 1D FTCS](ftcs-heat-consistency-and-lax-richtmyer-convergence.md), for summing local errors into a global error bound;
- a page expanding $n\log\bigl(1-4r\sin^2(h/2)\bigr)+\kappa t_n$ in powers of $h$ with $n=\kappa t_n/(rh^2)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=124), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 3.A, (3.A.1), printed p. 114, for the three-point update specialized to equal left and right probabilities. The main result is derived here.
