# Tree-structured hidden-state HMM

Nodes `V`, hidden states `Fin m`, observations
`Fin n`. The rooted tree is given by `parent`, which is `none` exactly at `root`, with a
`depth` that increases from a parent to its child. `O v x z` is the probability that node `v`
emits `x` in state `z` (the emission matrix `Oᵛ = P(xᵛ ∣ zᵛ)`); `T v i o j` is the probability
that node `v` moves to state `j` from state `i` when its parent's current state is `o`
(`none` at the root); `W v o j` is the probability that node `v` starts in state `j` when its
parent's first state is `o` (`none` at the root). `initWeight` and `transWeight` read the root's
kernels at `none` and every other node's kernels at `some` of its parent's state.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 2, paragraph "Probabilistic Model".
