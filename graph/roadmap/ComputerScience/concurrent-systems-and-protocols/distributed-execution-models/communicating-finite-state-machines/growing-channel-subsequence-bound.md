# A subsequence bound for a growing channel word

Let $x,y,z_1,z_2$ be words over a finite alphabet. Write $a\preceq b$ when
$a$ can be obtained from $b$ by deleting letters, not necessarily adjacent,
and write concatenation by juxtaposition. Suppose

$$
z_1\preceq z_2 \qquad\text{and}\qquad xz_2\preceq z_1 y.
$$

Then some cyclic shift of $x$ is a subsequence of $y$: there are words $u,v$
with $x=uv$ and $vu\preceq y$. All words may be empty.

## Depends on

- [Circular Subsequence](../../../../Biology/bioinformatics/rna-secondary-structure/combinatorics-of-rna-structures-permutations-and-words/de-bruijn-sequences/circular-subsequence.md)

## Proof depends on

- [Cancelling a shared word up to cyclic shift](cancellation-up-to-cyclic-shift.md)

## Sources

- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable verification problems for programs with unreliable channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94_ic.ps), *Information and Computation* 130(1) (1996), 71–90 (not read; unverified), read in the copy that the authors' archive lists for this article, a revised research report with its own page numbers: §4.1, pp. 9–10, definitions and Corollary 4.3.
