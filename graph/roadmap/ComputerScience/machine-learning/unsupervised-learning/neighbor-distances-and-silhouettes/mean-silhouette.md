# Mean Silhouette

For `n` indexed observations with `k` occupied labels, return `some ((∑ p, s p) / n)`,
where `s p` is the row silhouette, if `2 ≤ k < n`. Return `none` otherwise. The average
weights observations equally, not clusters equally.
