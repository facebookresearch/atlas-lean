# Next State

The next state `(S - ΔE, E + ΔE - ΔI, I + ΔI - ΔR, R + ΔR)` in susceptible, exposed,
infectious and removed order, computed simultaneously from the old state. In the chain-binomial
step, `ΔE ≤ S` by the cap and `ΔI ≤ E`, `ΔR ≤ I` by binomial support, so no truncation occurs.
