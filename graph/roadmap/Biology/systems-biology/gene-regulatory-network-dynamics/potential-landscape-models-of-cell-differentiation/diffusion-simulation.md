# Diffusion Simulation

The data of a simulation: a path `X` and a Brownian motion `W` in `ℝᵏ`, indexed by time
`t ≥ 0`, and for each observation interval `i` the noises `Zᵢʳ`, the numerical trajectory `Yᵢʳ`
and the predicted law at the end of the interval. `ModelsPotential` states the conditions on these
fields; this structure holds the raw data.
