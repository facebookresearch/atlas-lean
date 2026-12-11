# Scaled totals

For a finite-state real-weighted HMM with decidable state and symbol equality and a prefix
$x_0, \dots, x_T$, assume the sum of the backward weights is nonzero at every split $k + t = T$. For
any state $i$, each scaled backward transition or emission total at time zero, weighted by the first
observation and initial state, is the corresponding forward END entry times the inverse sum of the
time-zero backward weights. Source: generalising Churbanov and Winters-Hilt (2008), Appendix A,
Theorems 2–4, which state the scaling relationships for hidden Markov models with probability
parameters.
