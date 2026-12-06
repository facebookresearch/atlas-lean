# One input suffices

**One input suffices** (Cowan et al., Proposition 1). For any finite nonempty directed
network, if each node has an available nonzero intrinsic-dynamics parameter or a self-link,
then a controllable realization exists with the single all-ones input column. The least
number of independent inputs for which some input matrix admits a controllable realization
is therefore one.

`A` and `p` specify which parameters are available, rather than fixing their values in the
realization. In particular, cancellation between a self-link and an intrinsic pole does not
remove the available diagonal parameter. No positivity assumption on `p` is required.
The hypothesis `0 < N` makes explicit the nonempty-network condition: a system with no states
needs no inputs.

## Sources

- N. J. Cowan, E. J. Chastain, D. A. Vilhena, J. S. Freudenberg, C. T. Bergstrom, "Nodal dynamics, not degree distributions, determine the structural controllability of complex networks", PLoS ONE 7(6) (2012), e38398, Equations (1)–(4) and Proposition 1, https://doi.org/10.1371/journal.pone.0038398.
