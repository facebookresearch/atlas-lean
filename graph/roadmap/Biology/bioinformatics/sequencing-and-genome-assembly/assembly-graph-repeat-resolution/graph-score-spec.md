# k-mer size selection score

**k-mer size selection score** (Wick et al. 2017, "Short-read assembly"). Let
`score(c, d) = 1 / (c (d + 1) ^ 2)` be the score of a de Bruijn assembly graph with `c ≥ 1`
contigs and `d ≥ 0` dead ends (`graphScore`). Then:

1. for every nonempty finite set `K` of candidate k-mer sizes, with graphs `G_k` of `c_k ≥ 1`
   contigs and `d_k` dead ends, some `k* ∈ K` maximizes `score(c_k, d_k)` over `K`, so a graph
   `G_{k*}` can be selected;
2. the score is strictly decreasing in `c ≥ 1` for fixed `d`, and in `d` for fixed `c ≥ 1`;
3. one more dead end, from `d` to `d + 1`, is offset only by reducing the contig count by the
   factor `((d + 1) / (d + 2)) ^ 2`: for `c, c' ≥ 1`, `score(c, d) ≤ score(c', d + 1)` if and only
   if `c' ≤ c ((d + 1) / (d + 2)) ^ 2`, with equality of the scores exactly when
   `c' = c ((d + 1) / (d + 2)) ^ 2`;
4. in particular, for `c, c' ≥ 1`, a graph with `c` contigs and no dead ends scores strictly
   higher than a graph with `c'` contigs and one dead end when `c' > c / 4`, the same when
   `c' = c / 4`, and strictly lower when `c' < c / 4`; for example `score(4, 0) = score(1, 1) =
   1 / 4`.
