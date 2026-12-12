# Exec

Terminating big-step executions `Exec body c s t` (running `c` from `s` can terminate in `t`),
with procedure body `body`: `action f` steps from `s` to any `t ∈ f s`; `seq c₁ c₂` runs `c₁` then
`c₂`; `ite b c₁ c₂` runs `c₁` when `b s` and `c₂` when `¬ b s`; `while b c` stops at once when
`¬ b s` and otherwise runs `c` and then the loop again; `call` runs `body`.
