# Householder Update Cost

The sum of `4 (m - k)(n - k)` over the zero-based steps `0 ≤ k < min (m - 1) n`, with
natural-number subtraction. Each scheduled step charges four operations per entry of its
`(m - k) × (n - k)` trailing block, even for an identity step. Constructing the normals and
explicitly forming `Q` are not charged. For `m = n > 0` the final `4 · 1 · 1` term of Demmel's
cost sum is not scheduled.
