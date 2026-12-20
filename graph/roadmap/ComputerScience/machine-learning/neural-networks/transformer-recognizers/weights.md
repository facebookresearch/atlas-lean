# Attention weights of Hahn's models

For scores $a_1, \dots, a_n$ over the full row, hard
attention puts weight $1$ on the first position maximizing $a_j$ and $0$ elsewhere, and soft
attention uses $\operatorname{softmax}(a)$.

## Sources

- M. Hahn, "Theoretical limitations of self-attention in neural sequence models", TACL 8 (2020), §3, the weights $\hat a^{(k,h)}_{i,j}$ and footnote 1 (ties go to the first maximizer), read in arXiv:1906.06755v2.
