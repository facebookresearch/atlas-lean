# Singular Chain

A singular chain from `(S₀, I₀)` with `n` sheet departures: slow SIR arcs `arc j`,
`j ≤ n`, on alternating sheets `sheet j`, starting at `(S₀, I₀)`; each arc entered on its
attracting side (`I < I_c` on the normal-behavior sheet, `I > I_c` on the altered-behavior
sheet); each arc `j < n` lasts a positive time `duration j` and exits at the first positive
zero of the entry–exit integral with infective fraction off the threshold, then hands off to
the next arc on the opposite sheet; the terminal arc lies on the normal-behavior sheet, has
no further zero of the entry–exit integral, and tends to `(Sf, 0)`. Each slow arc solves the
classical SIR system with its sheet's transmission rate (`βn` on the normal-behavior sheet,
`βa` on the altered-behavior sheet), recovery rate `γ`, and removed fraction `1 - S - I`.
