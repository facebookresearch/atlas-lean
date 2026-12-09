# Left-maximal repeat

For a finite string `S` over an alphabet `σ` with decidable equality,
a word `ω` is a left-maximal repeat of `S` when at least two distinct characters precede its
occurrences: the set `leftChars S ω` of the characters `S[p - 1]` over the zero-based occurrences
`p` of `ω` (with a virtual start character, here `none`, before an occurrence at `p = 0`) has
at least two elements. Such a word occurs at least twice
(`IsLeftMaximal.two_le_length_occurrences`), so it is a repeat.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Preliminaries" (left-maximal repeat, with `S[0] := $`).
