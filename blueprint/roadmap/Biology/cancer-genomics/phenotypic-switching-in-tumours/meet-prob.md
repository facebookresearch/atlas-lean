# Probability of meeting a type

In a tumour of `n` cells with type proportions `x`, the
probability that a cell of type `I` meets a cell of type `J`, drawn uniformly from the other
`n - 1` cells: `(n x J - 1[J = I]) / (n - 1)`. It is a probability for `n ≥ 2` when every
`n x J` is the number of cells of type `J`; with Lean's `t / 0 = 0` it is `0` when `n = 1`.

## Sources

- Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587, Eq. (3).
