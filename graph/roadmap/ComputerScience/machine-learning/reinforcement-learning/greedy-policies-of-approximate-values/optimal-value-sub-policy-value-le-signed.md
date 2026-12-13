# Optimal Value sub policy Value le signed residual

For a stochastic MDP with finitely many states, a finite nonempty action set, and
discount `0 ≤ γ < 1`, let the deterministic stationary policy `π` be greedy for `W` and let
`πstar` be an optimal deterministic stationary policy. Write `e = T W - W`, where `T`
is the optimal Bellman operator and `W` is a real-valued state function. Pointwise,
`V* - Vπ ≤ Rπstar(e) - Rπ(e)`, where `V*` is the optimal value, `Vπ` is the value of `π`,
and `Rσ(e)` is the discounted value for the transition matrix of policy `σ` and reward `e`.
