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

- [Forward-time central-space (FTCS) scheme for the periodic 1D heat equation](periodic-1d-heat-ftcs-scheme.md): $S_r$ denotes the three-point update above. Rescaling time by $\kappa$ gives the unit-diffusivity convention on the linked page; the error is measured only at grid nodes and grid times.

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../real-functions/differential-calculus/taylor-theorem-with-lagrange-remainder.md): write $u^n_j=u(x_j,t_n)$ and expand about $(x_j,t_n)$. The spatial Taylor polynomials through degree five at $x_j\pm h$ cancel the odd terms. Thus $(S_ru^n)_j=u_j^n+rh^2u_{xx}+rh^4u_{xxxx}/12+R_x$, with $|R_x|\le rh^6 M_6/360$ (two remainders of size at most $h^6M_6/6!$). For $t_{n+1}\le T$, Taylor expansion in time through degree two gives $u_j^{n+1}=u_j^n+rh^2u_{xx}+r^2h^4u_{xxxx}/2+R_t$ with $|R_t|\le r^3h^6 M_6/6$, since $u_{tt}=\kappa^2\partial_x^4u$ and $u_{ttt}=\kappa^3\partial_x^6u$. At $r=1/6$ the fourth-derivative terms match.
- [Exact Fourier amplification factor and L²/L∞ stability of periodic 1D FTCS](ftcs-heat-fourier-amplification-and-stability.md): for $0<r\le1/2$ each update is a convex average, so $S_r$ contracts the grid supremum norm. The error starts at zero; applying this contraction at each step bounds the error at $r=1/6$ by $nh^6M_6(r/360+r^3/6)$. Substitution of $n=\kappa t_n/(rh^2)$ gives $1/360+r^2/6=1/135$. For the cosine test the amplification factor is $g(h)=1-4r\sin^2(h/2)$, hence $U_0^n=g(h)^n$. For $|h|\le1$ the factor is positive even at $r=1/2$. Expanding the cosine and the logarithm gives $\log g(h)=-rh^2+(r/12-r^2/2)h^4+(-r/360+r^2/12-r^3/3)h^6+R$. Evenness eliminates the odd powers, and Taylor’s theorem gives $|R|\le C_r h^8$ with $C_r=\max_{|x|\le1}|(\log g)^{(8)}(x)|/8!<\infty$. In $n\log g(h)+\kappa t_n$ the remaining error $nR$ is thus at most $\kappa T C_r h^6/r$ in absolute value, uniformly in all grid times under consideration. The leading term is $\kappa t_n(1-6r)h^2/12$ unless $r=1/6$, when the $h^4$ coefficient becomes $\kappa t_n/540$. Since $(e^z-1)/z\to1$ and $t_n\to t_*$, multiplying the exponential error by $e^{-\kappa t_n}$ yields both signed limits. Their nonzero coefficients prove the uniqueness and sharp-order assertions.

## Related topics

- [Local truncation error and Lax–Richtmyer convergence of periodic 1D FTCS](ftcs-heat-consistency-and-lax-richtmyer-convergence.md): gives the general consistency and convergence estimate in terms of the time step and squared spatial step, without resolving their cancellation.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=124), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 3.A, (3.A.1), printed p. 114, for the three-point update specialized to equal left and right probabilities, and Remark 3.A.3, (3.A.8), printed p. 115, for diffusion in the symmetric case. Deriving the centered spatial-difference and first-order time-difference estimates (3.A.3)–(3.A.5) by Taylor expansion is posed as an exercise in Task 3.A.1, printed p. 114. The periodic grid bound at ratio $1/6$, its explicit constant, and the sharp cosine-mode limits are deductions here, not claims of that task.
