# Nonperiodic Upwind Diffusion Step

One explicit nonperiodic upwind–diffusion pipe step:
`u i - dt / dx * (F i.succ - F i.castSucc)` with
`F = nonperiodicUpwindDiffusionFlux u dx a D g`, the conservative finite-volume
update with no reaction term.
