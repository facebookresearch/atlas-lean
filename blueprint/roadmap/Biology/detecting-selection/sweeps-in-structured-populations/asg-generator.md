# Generator of the ancestral selection graph

The counting process `K ∈ ℕ^d` of the
structured ancestral selection graph with migration kernel `b` jumps from `k` to `k + e_i` at rate
`α k_i` (branching), to `k - e_i` at rate `C(k_i, 2) / ρ_i` (coalescence) and to `k - e_i + e_j`
at rate `μ b(i, j) k_i` (migration), as in (3.7). The generator `Q` sends `F` to the function
whose value at `k` is the sum over colonies `i` of `α k_i (F(k + e_i) - F(k))`, of
`C(k_i, 2) / ρ_i (F(k - e_i) - F(k))` and of `∑_j μ b(i, j) k_i (F(k - e_i + e_j) - F(k))`, with
truncated subtraction in `ℕ^d` and the sum over all `j`.

## Sources

- Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (3.7).
