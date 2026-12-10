# Vertices of a genome with grafted reads

The trunk vertices `Sum.inl k` for
`k = 0, …, |G|` and, for each read index `i`, the read vertices `Sum.inr ⟨i, j⟩` for
`j < |reads[i].word|`.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 3, Theorem 1 (the genome as a trunk with the sampled substrings grafted onto it).
