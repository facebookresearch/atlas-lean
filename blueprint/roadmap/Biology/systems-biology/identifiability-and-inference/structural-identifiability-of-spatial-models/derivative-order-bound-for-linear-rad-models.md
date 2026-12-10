# Derivative-order bound for linear RAD models

This page asks how many derivatives of the observed output the differential-algebra approach needs before it can eliminate the unobserved states of a partially observed linear reaction–advection–diffusion model.

**Setting.** A linear reaction–advection–diffusion (RAD) model has $m$ species densities $u_1(x,t), \dots, u_m(x,t)$ on an interval in the space variable $x$, evolving in the time variable $t$. Each species has its own diffusion and advection coefficients, and linear reaction terms couple the species. Only a linear combination of the species (for instance the total density) is observed. The differential-algebra approach eliminates the unobserved states to obtain an *input–output equation*, a polynomial relation among partial derivatives of the observed output. The *order* of a partial derivative is its total number of differentiations in $x$ and $t$. For a single species $u(x,t)$, subscripts denote partial derivatives: $u_t = \partial u/\partial t$, $u_x = \partial u/\partial x$ and $u_{xx} = \partial^2 u/\partial x^2$. Here $D$ is the diffusion coefficient of that species, $v$ its advection velocity and $k$ its linear reaction rate.

**Theorem.** Every linear RAD model with $m \ge 2$ states reduces to polynomial input–output relations involving derivatives of order at most $4(m-1)$ in the output. The restriction $m \ge 2$ is needed: for $m = 1$ the bound would be $0$, yet the observed equation $u_t = D u_{xx} - v u_x + k u$ is itself the input–output relation and has order $2$ (the source's counting argument, which eliminates derivatives of unobserved states, is vacuous when there are none).

## Expansion

Applying the linear differential operators of the model to the observed combination and eliminating each unobserved species costs at most a fixed number of extra derivatives in $x$ and $t$, which gives the order bound.

## Sources

- A. P. Browning, M. Tască, C. Falcó, R. E. Baker, "Structural identifiability analysis of linear reaction-advection-diffusion processes in mathematical biology", *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 480(2286) (2024), 20230911, Theorem 1 (Section 2.4, Generic linear systems), <https://doi.org/10.1098/rspa.2023.0911> (preprint arXiv:2309.15326).
