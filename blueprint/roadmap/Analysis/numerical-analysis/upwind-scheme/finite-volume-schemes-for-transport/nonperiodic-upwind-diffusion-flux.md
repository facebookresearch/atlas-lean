# Nonperiodic Upwind Diffusion Flux

Face fluxes for the nonperiodic upwind–diffusion pipe scheme on `N` cells.
For `N > 0`, the inlet flux is `a * g - D * (u 0 - g) / dx`. For each non-last cell
`i`, its right-face flux is `a * u i - D * (u (i + 1) - u i) / dx`. The outlet flux
is `a * u last` (zero diffusive gradient). For `N = 0` there is just one face; its
flux is `a * g` and no cell value is read.
