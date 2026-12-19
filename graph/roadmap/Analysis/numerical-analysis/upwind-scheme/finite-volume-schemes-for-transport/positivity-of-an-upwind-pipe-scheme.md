# Positivity of an upwind pipe scheme

Take $N \ge 2$ cells of width $\Delta x > 0$, time step $\Delta t > 0$, velocity $a \ge 0$, diffusivity $D \ge 0$ and no reaction,
with inlet concentration $g \ge 0$ and zero diffusive gradient at the outlet. The face fluxes are
$F_0 = a g - D (u_0 - g)/\Delta x$ at the inlet, $F_{i+1} = a u_i - D (u_{i+1} - u_i)/\Delta x$ at the interior faces, for $0 \le i \le N-2$, and
$F_N = a u_{N-1}$ at the outlet, and the update is $u_i^+ = u_i - \frac{\Delta t}{\Delta x}(F_{i+1} - F_i)$. With
$\nu=a\Delta t/\Delta x$ and $\mu=D\Delta t/\Delta x^2$, the first cell satisfies $u_0^+=(1-\nu-2\mu)u_0+\mu u_1+(\nu+\mu)g$. For $1\le i<N-1$, $u_i^+=(\nu+\mu)u_{i-1}+(1-\nu-2\mu)u_i+\mu u_{i+1}$. The last cell satisfies $u_{N-1}^+=(\nu+\mu)u_{N-2}+(1-\nu-\mu)u_{N-1}$. For any cell data, the [inventory balance](inventory-of-a-nonperiodic-finite-volume-scheme.md) is $\sum_{i=0}^{N-1}\Delta x\,u_i^+-\sum_{i=0}^{N-1}\Delta x\,u_i=\Delta t(F_0-F_N)$. If $\nu+2\mu\le1$, then $\nu,\mu,1-\nu-2\mu,\nu+\mu,1-\nu-\mu$ are nonnegative; and if $\nu+2\mu\le1$ and all $u_i\ge0$, then all $u_i^+\ge0$.

## Sources

- L. R. Hellevik, *Numerical Methods for Engineers*, NTNU, Section 7.3, criterion for positive coefficients, Equations 7.18–7.21, <https://leifh.folk.ntnu.no/teaching/tkt4140/>.
- *Numerical Methods I* lecture notes, University of Münster, Chapter 2 (advection equation), Section 2.2, upwind schemes and the CFL condition (2.7), <https://www.uni-muenster.de/imperia/md/content/physik_tp/lectures/ws2016-2017/num_methods_i/advection.pdf>.
