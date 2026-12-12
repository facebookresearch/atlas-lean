# Population State

The population susceptibility and force of infection at time `t` for `N` individuals: the
averages `(1/N) ∑_k γ(e_k, t - τ_k)` and `(1/N) ∑_k λ(e_k, t - τ_k)`, where, for individual `k`,
`e_k` is the profile mark of its current infection, the one numbered `B_k(t)`, and `τ_k` is the
time of that infection. In `IsEpidemic`, `B` counts infections since time zero, the infection
times start at `τ_{k,0} = 0` and `τ_{k,i}` for `i > 0` is the time of infection `i`, possibly
infinite; the initial profile includes any infection age already present at time zero.
