# Genome with grafted reads

The edge-labelled tree on `GraftVertex G reads` rooted at
`Sum.inl 0`. The trunk is the path `inl 0 → inl 1 → ⋯ → inl |G|`, the edge into `inl (k + 1)`
labelled `G[k]`. Read `i` is the path `inl s → inr ⟨i, 0⟩ → ⋯ → inr ⟨i, |w| - 1⟩`, where
`s = reads[i].start` and `w = reads[i].word`, the edge into `inr ⟨i, j⟩` labelled `w[j]`. The
depth of `inl k` is `k` and the depth of `inr ⟨i, j⟩` is `s + j + 1`.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 3, Theorem 1 (a labelled tree formed by grafting the sampled substrings in the positions where they were sampled).
