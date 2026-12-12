# Number of `k`-saturated 2-regular simple stacks

`kSaturatedCount k n` is the number
$LO_k(n)$ of 2-regular simple stacks on $[n]$ that are saturated and have exactly $k$ fewer arcs
than `maxArcs 2 n`: the number of secondary structures `P` in
`structures (fun _ _ : Unit => True) (2 - 1) (List.replicate n ())`
with `P.card + k = maxArcs 2 n` such that `insert a P` is not a secondary structure for any pair
`a` of positions in $\{0, \dots, n - 1\}$ that is not in `P`.

## Sources

- Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1 and Section 3 (after Clote 2006).
