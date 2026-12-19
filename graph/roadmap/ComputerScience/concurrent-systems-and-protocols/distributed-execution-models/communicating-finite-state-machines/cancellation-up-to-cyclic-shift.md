# Cancelling a shared word up to cyclic shift

Let $x,y,z$ be finite words over a finite alphabet, allowing empty words.
Write $a\preceq b$ when deleting zero or more letters from $b$ leaves $a$ in
order, and use juxtaposition for concatenation. If $xz\preceq zy$, then
some cyclic shift of $x$ is a subsequence of $y$: there are words $u,v$,
possibly empty, with $x=uv$ and $vu\preceq y$.

## Depends on

- [Circular Subsequence](../../../../Biology/bioinformatics/rna-secondary-structure/combinatorics-of-rna-structures-permutations-and-words/de-bruijn-sequences/circular-subsequence.md)

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable verification problems for programs with unreliable channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94_ic.ps), *Information and Computation* 130(1) (1996), 71–90 (not read; unverified), read in the copy that the authors' archive lists for this article, a revised research report with its own page numbers: §4.1, pp. 9–10, definitions and Lemma 4.2.
