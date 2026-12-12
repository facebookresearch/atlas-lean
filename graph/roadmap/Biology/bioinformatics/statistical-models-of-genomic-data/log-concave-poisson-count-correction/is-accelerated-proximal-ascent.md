# Is Accelerated Proximal Ascent

Accelerated proximal gradient ascent with input step sizes and momentum coefficients:
`u 0 = y 0 = ψ₀`; `u (k + 1) = project (y k + step k • g)`, where `g q` is the derivative of
`gridLogLikelihood η n` in coordinate `q` at `y k`; and
`y (k + 1) = u (k + 1) + momentum k • (u (k + 1) - u k)`. `u` records the projected iterates and
`y` the extrapolated points; the predicate records the update and its projection step, with no
schedule or convergence guarantee.
