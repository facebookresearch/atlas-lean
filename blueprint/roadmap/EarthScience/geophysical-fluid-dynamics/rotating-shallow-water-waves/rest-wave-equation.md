# Zero-rotation linear shallow water implies the wave equation

Zero rotation reduces to the
1D wave equation. Let `η` and `u` be fields of $(t,x)$, viewed as independent of `y`, with $v=0$,
satisfying $\mathrm{restSystem}\,g\,H\,0\,0$. If for every $t,x$ the space slices of `η` and `u`
have derivatives $\eta_x(t,x)$ and $u_x(t,x)$ (the functions `ηx` and `ux`), the time slice of $u_x$
has derivative $\partial_x(\partial_tu)$ at `t` (mixed-derivative commutation), and
$\eta_x(t,\cdot)$ is differentiable at `x`, then $\partial_t^2\eta=gH\,\partial_x\eta_x$ at $(t,x)$,
where $\partial_t^2\eta$ is the derivative at `t` of $s\mapsto\partial_s\eta(s,x)$, each taken with
`deriv`.
