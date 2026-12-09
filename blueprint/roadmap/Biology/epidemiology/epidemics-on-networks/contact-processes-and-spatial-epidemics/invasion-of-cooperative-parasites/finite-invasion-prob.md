# Finite Invasion Prob

Probability of reaching `u * N` cumulative infections by generation `t`, averaged
uniformly over all half-edge matchings. Conditional on the matching, every parasite chooses
an incident half-edge independently and uniformly each generation, and singleton attacks
use independent Bernoulli trials with success probability `ρ`. For an inadmissible graph
with no matching or no available half-edge, the finite-horizon formula is still defined.
