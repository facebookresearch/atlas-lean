# Score in PROTEIN THREADING

In PROTEIN THREADING: for `m` core segments, segment `i` of length `cᵢ`, and the sequence `a` of length `n`, `f(t)` is Lathrop's equation (4), the sum of three terms. Each looks up a score table, an argument the table does not list scoring `0`, and `π(C_{i,j}, t) = a[tᵢ + j]` is the character threaded into the vertex `C_{i,j}`:

- the vertex scores (1): the sum over the segments `i < m` and the positions `j < cᵢ` of `σ_v` at (`π(C_{i,j}, t)`, the vertex label of `C_{i,j}`);
- the edge scores (2): the sum over the listed edges, from tail `C_{i,j}` to head `C_{i',j'}` with label `d`, of `σ_e` at (`π(C_{i',j'}, t)`, `π(C_{i,j}, t)`, `d`), the head's character first;
- the loop scores (3): the sum over the loop regions `i ∈ {0, …, m}` of `σ_l` at the contiguous subsequence `a[x, y)`, which runs from the end of segment `i - 1`, `x = t_{i-1} + c_{i-1}` (`x = 0` when `i = 0`), to the start of segment `i`, `y = tᵢ` (`y = n` when `i = m`).

A list entry that is not present (an index beyond the end of its list) reads as $0$.
