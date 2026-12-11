# (§11.3.2)

**(§11.3.2)** Building an array costs O(n lg n): with `n ≤ |t|` and `t`
Braun, `Tadds xs n t ≤ (|xs| + 1) · (⌊log₂ (|t| + |xs|)⌋ + 3)`. The
`+3` absorbs the per-call unit and the `+1` from the height bound; the
logarithm grows because the tree grows by at most one element per step
(`height_update1_le`) and `log2` is monotone.
