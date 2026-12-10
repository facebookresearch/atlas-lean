# Right-maximal repeat

For a finite string `S` over an alphabet `σ` with decidable
equality, a word `ω` is a right-maximal repeat of `S` when at least two distinct characters follow
its occurrences: the set `rightChars S ω` of the characters `S[p + |ω|]` over the zero-based
occurrences `p` of `ω` (with a virtual end character, here `none`, after an occurrence that ends
`S`) has at least two elements. Such a word occurs at least twice
(`IsRightMaximal.two_le_length_occurrences`), so it is a repeat.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Preliminaries" (right-maximal repeat).
