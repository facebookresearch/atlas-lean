# Backward extensions of a word

For a word `x`, the words `a · x[..k-1]` for the letters
`a`: drop the last letter of `x` and prepend `a`. For a `k`-mer `x` with `k ≥ 1` these are the
`σ` potential in-neighbours of `x` in a node-centric de Bruijn graph.

## Sources

- R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4), Section 2 (the `backward(x, a)` operation).
