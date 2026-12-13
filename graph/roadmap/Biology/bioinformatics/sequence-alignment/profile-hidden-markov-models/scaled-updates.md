# Scaled updates

For a real-weighted HMM with finite state and symbol types and decidable equality, a prefix
$x_0, \dots, x_T$, any state $i$, and nonzero sums of backward weights at every split $k + t = T$,
the ratios of scaled backward totals equal the ratios of forward END counts: over nonzero outgoing
edges for transitions and over all symbols for emissions. Division is totalized at zero;
`transition_update` and `emission_update` give the probability interpretation under their
hypotheses: normalized parameters, positive likelihood and a positive row denominator. Source:
generalising Churbanov and Winters-Hilt (2008), Appendix A and "Parameters update", which state it
for hidden Markov models with probability parameters.
