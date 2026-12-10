# Number of saturated regular simple stacks

`saturatedCount m n k` is the number
$R_s(n, k; m)$ of saturated $m$-regular simple stacks on $[n]$ with exactly $k$ arcs: the number
of secondary structures `P` with $k$ pairs in
`structures (fun _ _ : Unit => True) (m - 1) (List.replicate n ())`
such that `insert a P` is not a secondary structure for any pair `a` of positions in
$\{0, \dots, n - 1\}$ that is not in `P`. A pair $(i, j)$ of positions stands for the arc
$(i + 1, j + 1)$ on $[n]$, and the minimum hairpin $m - 1$ (a natural-number difference) for the
arc length condition $j - i \ge m$.

## Sources

- Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 3.
