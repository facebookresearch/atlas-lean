# Nonperiodic Upwind Diffusion Step

One explicit step of the nonperiodic upwind–diffusion pipe scheme on $N$ cells with values
$u_0, \dots, u_{N-1}$: with time step $\Delta t$, cell width $\Delta x$, velocity $a$,
diffusivity $D$, inlet concentration $g$ and the face fluxes $F_0, \dots, F_N$ of the scheme for
these data, the new cell values are $u_i^+ = u_i - \frac{\Delta t}{\Delta x}(F_{i+1} - F_i)$
for $0 \le i \le N - 1$, with no reaction term.
