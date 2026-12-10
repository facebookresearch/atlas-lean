# Left-diverse internal node of the suffix tree of a string

For a finite string `S` over an
alphabet `σ` with decidable equality and a list `w` of letters of `σ` and terminators (`none`), `w`
is the path label of a left-diverse internal node of the suffix tree of `S` (the radix trie of the
suffixes of `S` with a terminator appended, each stored with its starting position) when some node
of the suffix tree, reached from the root along whole edges whose labels spell `w`, has at least
one child and stores below it two suffixes whose starting positions have different left
characters. The left character of position `p` is `S[p - 1]`, or a virtual start character `#`
outside `σ` when `p = 0`.

## Sources

- A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding minimal absent words*, BMC Bioinformatics 10 (2009), 137, subsection "Suffix trees", Definitions 4 and 5.
