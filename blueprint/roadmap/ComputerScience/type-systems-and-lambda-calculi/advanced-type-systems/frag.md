# The fragment's types

`Frag n false σ` says that `σ` is `n`-negative: a variable, or an
unbounded block `∀α₀..αₙ. ¬σ'` with `σ'` positive. `Frag n true τ` says that `τ` is
`n`-positive: `⊤`, or a bounded block `∀α₀≤φ₀..αₙ≤φₙ. ¬τ'` with negative bounds and body (Pierce,
Definitions 6.3.5-6.3.6). Block bodies are opened cofinitely. The bounds are negative types of the
enclosing scope, so no bound mentions its own block's variables, which is Pierce's stipulation.
The cofinite encoding agrees with Pierce's definition when the type of variables `Var` has a fresh
name for every finite set (`HasFresh`), as `isStmt_eq_true_iff` assumes.
