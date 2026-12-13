# Nonperiodic Upwind Diffusion Flux

Face fluxes $F_0, \dots, F_N$ of the nonperiodic upwind–diffusion pipe scheme on $N$ cells
with values $u_0, \dots, u_{N-1}$, cell width $\Delta x$, velocity $a$, diffusivity $D$ and inlet
concentration $g$. For $N \ge 1$, the inlet flux is $F_0 = a g - D (u_0 - g)/\Delta x$, the
interior fluxes are $F_{i+1} = a u_i - D (u_{i+1} - u_i)/\Delta x$ for $0 \le i \le N - 2$, and
the outlet flux is $F_N = a u_{N-1}$. For $N = 0$ there is a single face, with flux $F_0 = a g$.
