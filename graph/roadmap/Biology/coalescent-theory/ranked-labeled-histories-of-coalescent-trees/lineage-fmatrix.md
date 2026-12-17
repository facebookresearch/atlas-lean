# Lineage FMatrix

The **F matrix** of size `r` of a list `L` of lineage sets, listed from the most recent
interval (`L[0]`) towards the root: on and below the diagonal (`j ≤ i`), the number of
lineages common to `L[r - 1 - i]` and `L[r - 1 - j]`; zero above it. Rows and columns are
indexed from the root, from `0`: index `i` is the source's interval `i + 1`.
