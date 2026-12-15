# Foster–Lyapunov criterion for absorption in a stochastic reaction network

Let `o` be a
state of a stochastic reaction network `M` with finitely many species and reactions, and let
`L : ℕ^S → ℕ` be a level with finite sublevel sets such that at every state `x ≠ o` some reaction
of positive propensity lowers `L`, and `M.generator L x ≤ 0` at every state `x` with `m ≤ L x`.
Then from every state `x` the jump chain of `M` reaches `o` with probability one:
`hitProb M.jumpPMF o x = 1`.

## Sources

- derived here, from the maximum principle `ProbabilityTheory.le_zero_of_le_average_of_drift` applied to one minus the hitting probabilities, which solve the first-step equations (J. R. Norris, *Markov Chains*, 1997, §1.3); a drift condition in the manner of F. G. Foster, Ann. Math. Statist. 24 (1953), 355–360.
