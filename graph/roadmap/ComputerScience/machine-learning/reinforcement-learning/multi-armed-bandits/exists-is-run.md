# Existence of the runs of StoSOO

Let `(X_{h,i}, x_{h,i})` be a hierarchical partition of a
set `𝒳` with branching factor `K`, fix a rule to break ties and a reward sequence `(y_j)_{j ≥ 0}`
in `[0, 1]`, and let `m_H` be the number of the centers `x_{h,i}` of the nodes of depth `h ≤ H`.
For all integers `k ≥ 1`, `H ≥ 0` and `n` with `k + 1 ≤ n ≤ k m_H`, and every `δ ∈ (0, 1)`,
StoSOO with the parameters `k`, `H`, `n` and `δ`, this rule and these rewards has a run: its sweeps
make `n` evaluations, and it returns a point.

The monograph defines StoSOO by sweeps repeated until the budget is spent: "Set t = 1 (round
number)" and "while t ≤ n do" (Munos, Figure 4.8, p. 77 of HAL version hal-00747575v5), with
`t ← t + 1` after each evaluation, so that StoSOO makes no evaluation after the evaluation `n`.
These counters do not by themselves show that the sweeps reach `n` evaluations. In the 2013 paper's
Algorithm 1 (Valko, Carpentier and Munos, p. 21), `t` starts at `0` under the same loop, which
allows an evaluation number `n + 1`. This theorem says that the sweeps do reach `n` evaluations, so
that a run ends after exactly `n` evaluations. Every b-value is at least `0`, so each sweep
evaluates or expands at the shallowest depth at most `h_top` where the tree has a leaf; the expanded
nodes are of depth at most `H`; and if no depth at most `h_top` had a leaf, every node of depth at
most `H` would be expanded, with `k` evaluations at its center, `k m_H ≥ n` in all.

In Lean, a run is `IsRun P k H n δ τ y acts x`, whose conditions on the parameters are the
hypotheses here, with `m_H` the cardinality of `centersUpTo P H`; given the rewards and the rule,
the run is unique (`IsRun.unique`). These conditions supply the run required by the depth and loss
bounds; their other hypotheses are unchanged. Depths and indices are counted from `0`.
