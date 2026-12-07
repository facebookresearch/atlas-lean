# Tree Length sfs Length

Suppose that for each `2 ≤ k ≤ n` the epoch list `ps.getD (n - k) []` consists of `k`
positive block sizes summing to `n`. For any real epoch weights `T`, the sum of the unfolded
class lengths over `1 ≤ i < n` is the sum of `k * T k` over these epochs. This is the
`sum_sum_count_mul_eq_sum_mul` identity from `SFSFolded` written using `treeLength`.
