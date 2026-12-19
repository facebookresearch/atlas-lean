# Truncated-horizon bound for history-dependent policies

Let `M` be a stochastic Markov
decision process with finitely many states and finitely many actions, at least one, and let
`γ ≥ 0`. For every history-dependent randomized policy `π`, initial state `s₀`, horizon `N` and
terminal value `W` on states, the discounted expected rewards of the first `N` stages under `π`
from `s₀`, plus `γ ^ N` times the expected value of `W` at the state reached after `N`
transitions, are at most `N` steps of value iteration from `W`, evaluated at `s₀`.
