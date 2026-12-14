# Error of upwind transport in a finite pipe

Let $\ell,T>0$, $N\ge1$, $\Delta x=\ell/N>0$ and $\Delta t>0$. Set $t_n=n\Delta t$ for $n\ge0$,
$x_i=(i+1)\Delta x$ for $i=0,\ldots,N-1$, and $x_{-1}=0$. Let $u$ be a jointly $C^2$ solution of
$u_t+a u_x=0$ with $a>0$ on $[0,\ell]\times[0,T]$, with $|u_{tt}|\le B_{tt}$ and
$|u_{xx}|\le B_{xx}$ there. Take the partial derivatives within their closed slice intervals,
including at the endpoints.

Write $w_i^n=u(x_i,t_n)$ for the exact nodal samples, not cell averages. Let
$0<\nu=a\Delta t/\Delta x\le1$. Use exact inflow $v_{-1}^n=w_{-1}^n$ whenever $t_n\le T$ and the
update $v_i^{n+1}=(1-\nu)v_i^n+\nu v_{i-1}^n$ at each evolved node $i=0,\ldots,N-1$ whenever
$t_{n+1}\le T$. Write $E_n=\max_{0\le i<N}|v_i^n-w_i^n|$ and assume $E_0\le\varepsilon_0$.

For every step with $t_{n+1}\le T$, the maximum absolute defect of the exact samples and the
increase in maximum error both satisfy the one-step bound. With
$C=(\Delta t\,B_{tt}+a\,\Delta x\,B_{xx})/2$, these bounds are

$$
\max_{0\le i<N}\left|w_i^{n+1}-\bigl((1-\nu)w_i^n+\nu w_{i-1}^n\bigr)\right|
\le\Delta t\,C,\qquad E_{n+1}\le E_n+\Delta t\,C.
$$

For every $n$ with $t_n\le T$, $E_n\le\varepsilon_0+TC$.

The scheme's coefficients are nonnegative and sum to one, and Taylor's theorem bounds the local
defect. Splitting, roundoff and the general Lax equivalence theorem are outside this result.
Matching physical length, time and concentration scales to this nodal theorem is a separate step:
the bound above does not by itself establish that correspondence, and error results for periodic
grids do not apply to this inflow boundary.

## Sources

- *Numerical Methods I* lecture notes, University of Münster, Chapter 2 (advection equation), Section 2.2, upwind schemes and the CFL condition (2.7), <https://www.uni-muenster.de/imperia/md/content/physik_tp/lectures/ws2016-2017/num_methods_i/advection.pdf>.
- L. R. Hellevik, *Numerical Methods for Engineers*, NTNU, Section 7.3, criterion for positive coefficients, Equations 7.18–7.21, <https://leifh.folk.ntnu.no/teaching/tkt4140/>.
