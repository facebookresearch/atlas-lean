# Contiguity of equivalent deletions

**Setting.** Let $r = r_0 r_1 \cdots r_{N-1}$ be a word of length $N$ over any alphabet, read as a reference sequence, and let $\ell$ be a natural number; positions are counted from $0$. For $j + \ell \le N$, let $D_j$ be the deletion of the length-$\ell$ block $r_j \cdots r_{j+\ell-1}$, which leaves the word $r^{(j)} = r_0 \cdots r_{j-1}\, r_{j+\ell} \cdots r_{N-1}$. Two such deletions $D_i, D_j$ are **equivalent** if $r^{(i)} = r^{(j)}$.

**Theorem.**

1. (Neighbours.) For $j + 1 + \ell \le N$, $D_j$ and $D_{j+1}$ are equivalent if and only if $r_j = r_{j+\ell}$.
2. (Overlapping deletions.) If $i < j < i + \ell$, $j + \ell \le N$ and $D_i$ and $D_j$ are equivalent, then every $D_k$ with $i \le k \le j$ is equivalent to $D_i$ and to $D_j$.
3. (Distant deletions.) If $i + \ell \le j$, $j + \ell \le N$ and $D_i$ and $D_j$ are equivalent, then every $D_k$ with $i \le k \le j$ is equivalent to $D_i$ and to $D_j$.
4. For $i \le j$ with $j + \ell \le N$, $D_i$ and $D_j$ are equivalent if and only if $r_k = r_{k+\ell}$ for every $k$ with $i \le k < j$.
5. For $j + \ell \le N$ there are $a \le j \le b$ with $b + \ell \le N$ such that a deletion $D_k$ ($k + \ell \le N$) is equivalent to $D_j$ if and only if $a \le k \le b$, and $r_k = r_{k+\ell}$ for $a \le k < b$: each equivalence class is a contiguous run of start positions $\{a, a+1, \dots, b\}$, and the stretch $r_a \cdots r_{b+\ell-1}$ has period $\ell$.
6. If $i + \ell \le N$, $k + \ell \le N$ and $D_i$ and $D_k$ are equivalent, then the block deleted by $D_k$, as the $\ell$-tuple $t \mapsto r_{k+t}$, lies in the rotation orbit of the block $t \mapsto r_{i+t}$ deleted by $D_i$: the deleted alleles in one class are cyclic rotations of one another.
7. (Insertions.) For $j \le N$, a word $s$ of length $\ell$ and a word $a$, inserting $s$ into $r$ after its first $j$ letters gives $a$ if and only if $j + \ell \le |a|$, the deletion of the length-$\ell$ block of $a$ at $j$ leaves $r$, and that block is $s$.

## Remarks

Assmus, Kleffe, Schmitt and Brockmann (Methods and Algorithms, section 2) state Theorems 1–3 for a reference sequence of nucleotides with positions counted from $1$; their $D_{j+1}$ is the $D_j$ here. By item 4 the class of a deletion is found by extending from it in both directions while $r_k = r_{k+\ell}$ holds. By item 7, with the roles of the reference and the alternative sequence exchanged, the insertions of length $\ell$ into $r$ that give $a$ correspond, by their positions, to the deletions from $a$ that leave $r$, so the same holds for insertions. Two equivalent deletions produce the same alternative sequence although their positions and deleted alleles differ.

## Expansion

Shifting a deletion one base to the right removes $r_{j+\ell}$ instead of $r_j$ and keeps everything else, so the two products agree exactly when those two bases match, which is part 1. For two equivalent deletions, comparing the products letter by letter forces the stretch between them to be built from repeated copies of the deleted block, and part 1 then applies at every intermediate shift, which gives parts 2 and 3 and the transitivity needed for contiguity. Choosing one canonical representative per class (for instance the leftmost start) removes duplicate database entries that a fixed distance window would either miss or wrongly merge, and shows that the precise position of an indel inside a repeat is not identifiable from sequence alone.

## Sources

- J. Assmus, J. Kleffe, A. O. Schmitt, G. A. Brockmann, "Equivalent indels — ambiguous functional classes and redundancy in databases", PLoS ONE 8(5): e62803 (2013), Theorems 1–3, <https://doi.org/10.1371/journal.pone.0062803>, PMCID PMC3642179.
