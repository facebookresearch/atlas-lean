# Is Reward Process

`μ` is the law of a Markov reward process with transition matrix `P` (`P i j` the probability
of moving from `j` to `i`) and reward laws `q i j` on the transition from `j` to `i`, started in
each living state `j`. That is: (1) every `q i j` is a probability measure; (2) every `μ j` is a
probability measure; (3) `q i a` is the point mass at `0` for every dead state `a`, so the dead
collect nothing; (4) `r ↦ r^k` is integrable under `q i (inl j)` for every `k ≥ 1` and living `j`;
(5) for every `n`, states `x₀, …, x_n` and measurable `B₀, …, B_{n-1}`, the probability under `μ j`
that the path visits `x₀, …, x_n` and the reward at each step `t < n` lies in `B_t` is
`[x₀ = j] ∏_{t<n} P(x_{t+1}, x_t) q(x_{t+1}, x_t)(B_t)`. The reward at time `t` belongs to the
transition from `x_t` to `x_{t+1}`, including a transition into a dead state.
