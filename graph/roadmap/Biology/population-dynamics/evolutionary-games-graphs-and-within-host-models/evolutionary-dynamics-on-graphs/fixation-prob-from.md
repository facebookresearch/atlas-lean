# Fixation probability of a Moran process on mutant sets

For a real matrix `P` indexed by
the mutant sets of the finite vertex set `V`, `fixationProbFrom P S` is the limit as `n → ∞` of
the entry `Pⁿ(S, V)` of the `n`-th power of `P` at the all-mutant state `V`; `limUnder` gives an
unspecified value where the limit does not exist. When `P` is a stochastic matrix and `V` is
absorbing (`P(V, V) = 1`), `Pⁿ(S, V)` is the probability that the process started from `S` has
reached fixation within `n` steps, and the limit is the probability that the mutants started from
`S` fix.

## Sources

- S. Yagoobi, N. Sharma and A. Traulsen, "Categorizing update mechanisms for graph-structured metapopulations", J. R. Soc. Interface 20 (2023) 20220769, Appendix A.2 (the fixation probability `ϕ(n)`).
