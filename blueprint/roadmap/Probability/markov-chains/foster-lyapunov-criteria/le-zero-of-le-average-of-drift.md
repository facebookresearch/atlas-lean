# Maximum principle under a Foster–Lyapunov drift condition

Let `o : X`, let each state
`x` have finitely many moves `next x i` (`i : ι`) with weights `w x i ≥ 0`, and let `L : X → ℕ`
be a level whose sublevel sets `{x | L x ≤ n}` are finite, such that at every state `x ≠ o` the
weights sum to `1`, some move of positive weight lowers the level (`L (next x i) < L x`), and, if
`m ≤ L x`, the level does not grow in mean: `∑ᵢ w x i L (next x i) ≤ L x`. Then every
`g : X → ℝ` that is bounded above by some `B`, with `g o ≤ 0` and
`g x ≤ ∑ᵢ w x i g (next x i)` at every `x ≠ o`, satisfies `g x ≤ 0` at every state `x`.

## Sources

- derived here. It is a deterministic form of a drift criterion in the manner of F. G. Foster, Ann. Math. Statist. 24 (1953), 355–360: one minus the probabilities of reaching `o` satisfies its hypotheses, by the first-step equations of the hitting probabilities (J. R. Norris, *Markov Chains*, 1997, §1.3).
