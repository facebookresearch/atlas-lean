# End Row eq paths

For a finite-state real-weighted HMM with decidable state and symbol equality, observations
through $x_T$, and state $i$, each END entry equals the sum over all paths of $T + 1$ states of
their joint weight times the number of uses of its transition or emission. No positivity is
required. Source: generalising Churbanov and Winters-Hilt (2008), Methods, the marginalization after
Eqs. (4) and (6), and Theorem 1, which state it for hidden Markov models with probability parameters
(Theorem 1 for the emission counts).
