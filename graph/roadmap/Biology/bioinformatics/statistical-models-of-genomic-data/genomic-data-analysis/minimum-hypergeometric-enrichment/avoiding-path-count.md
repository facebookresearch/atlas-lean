# Lattice paths avoiding the mHG rejecting points

For `N B : ℕ`, `p : ℝ`, `n : ℕ` and
`b : ℤ`, `Π_R(n, b)` is the number of monotone lattice paths from `(0, 0)` to `(n, b)` with steps
`(1, 0)` and `(1, 1)` that visit no rejecting point, that is, no grid point `(k, j) ∈ ℕ × ℕ` with
`1 ≤ k < N` and `HGT(j; N, B, k) ≤ p`. Here `HGT(j; N, B, k)` is the hypergeometric upper tail
`upperTail (hypergeometric N k B hk hB).toMeasure j`, the probability of at least `j` marked items
in `B` draws without replacement from `N` items of which `k` are marked, when `hk : k ≤ N` and
`hB : B ≤ N`, and `0` otherwise. A path is encoded by its steps `s : Fin n → Bool`, step `i` being
`(1, 1)` when `s i` holds and `(1, 0)` otherwise; it visits the points `(k, b_k(s))` for
`0 ≤ k ≤ n`, where `b_k(s)` is the number of `(1, 1)` steps among the first `k`, and ends at
`(n, b_n(s))`. Eden, Lipson, Yogev and Yakhini (2007), "Calculating the p-value of the mHG
score".
