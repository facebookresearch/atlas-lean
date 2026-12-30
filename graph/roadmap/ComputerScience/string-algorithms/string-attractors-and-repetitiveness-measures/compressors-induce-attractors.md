# Dictionary compressors induce string attractors

For every string $T$: the set of first positions of the phrases of any bidirectional macro scheme is a string attractor, so $\gamma(T) \le b(T)$; every LZ77 factorization is a bidirectional macro scheme, so $b(T) \le z(T)$; the text positions corresponding to BWT run boundaries form a string attractor, so $\gamma(T) \le r(T)$; and $z(T) \le z_{\mathrm{no}}(T) \le g_{\mathrm{rhs}}(T)$, where $g_{\mathrm{rhs}}(T)$ is the size of a smallest grammar for $T$ measured, as Navarro measures it, by the total length of its right-hand sides, and $z_{\mathrm{no}}$ is the number of phrases of the greedy LZ77 factorization whose phrases may not overlap their earlier occurrences. The first positions include the explicit-symbol positions (the positions of the letter phrases). Navarro states $\gamma \le b$ (Section 3.9), and Kempa and Prezza take both endpoints of every copy phrase together with the explicit-symbol positions, which gives an attractor of size at most $2b$ (Theorem 3.6). Navarro states $z \le z_{\mathrm{no}} \le g$ with that measure of grammar size (Sections 3.2.3 and 3.4). The bound $z_{\mathrm{no}} \le g$ for the SLP rule count is Rytter's and is not claimed here.

## Proof sketch

For a macro scheme, any substring either contains a phrase start or lies inside a single copied phrase; following the copy pointer moves the occurrence, and following the finite pointer chain of any one of its positions down to a letter phrase shows that some copy eventually contains a phrase start (a substring that crosses a phrase boundary contains the first position of the later phrase, which is why the first positions, and not only the explicit-symbol positions, are needed). LZ77 phrases copy from the left and terminate trivially. For the BWT, take the text positions whose BWT letter starts a run. Reading an occurrence of a substring right to left by LF steps visits one BWT row per letter; inside a run LF shifts rows by the same offset, so moving the starting row up by the smallest distance from a visited row to the start of its run gives another occurrence of the same substring, and that occurrence visits a run start. For the grammar bound, cutting the text at the leftmost occurrences of the grammar's nonterminals yields a non-overlapping LZ-style parse with at most one phrase per right-hand-side symbol, hence at most $g_{\mathrm{rhs}}$ phrases (Navarro, Section 3.4), and the greedy parse is no larger.

## Depends on

- [String attractors](../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/string-problems/is-string-attractor.md)
- [Grammar size $g$ and bidirectional macro scheme size $b$](grammar-and-macro-measures.md)
- [Size $z$ of the greedy LZ77 factorization](lz77-factorization-size.md)
- [Number $r$ of runs in the Burrows–Wheeler transform](bwt-run-count.md)

## Proof depends on

- [LF-mapping from the last column](../burrows-wheeler-transform-and-fm-index/lf.md)

## Sources

- Dominik Kempa, Nicola Prezza, "At the Roots of Dictionary Compression: String Attractors", STOC (2018), arXiv:1710.10964, Section 2 (bidirectional parses; LZ77 as a particular case), Theorem 3.6, Lemma 3.7 and Theorem 3.9.
- Wojciech Rytter, "Application of Lempel–Ziv Factorization to the Approximation of Grammar-Based Compression", Theoretical Computer Science 302(1-3) (2003).
- Gonzalo Navarro, "Indexing Highly Repetitive String Collections, Part I: Repetitiveness Measures", ACM Computing Surveys 54(2) (2021), arXiv:2004.02781v10, Section 3.2.3 ($z \le z_{\mathrm{no}}$), Section 3.4 (grammar size as the sum of right-hand-side lengths, and $z_{\mathrm{no}} \le g$) and Section 3.9 ($\gamma \le b$).
