# Posterior Row

For a finite-state real-weighted HMM with decidable state and symbol equality, observations
through $x_T$, a state $i$ and a transition or emission key, sum the path count weighted by joint
path weight divided by observation likelihood. This is a posterior mean for stochastic parameters
and positive likelihood; Lean's quotient is zero at zero likelihood. Source: Churbanov and
Winters-Hilt (2008), Methods, parameter updates.
