# Complexity of sampling

Given a tree decomposition `D` of `G_F` of width at most `w`, the
precomputation (Algorithm 1) on its elimination form costs at most `4 ^ (w + 1) (|F| + n)` and each
sample (Algorithm 2) at most `4 (|F| + n)`, where `|F|` is the number of design functions
(`card_designFactor`) and the cluster tree has `n + 1` nodes.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Theorem 1 and Additional file 1, Section I, Proposition 3.
