# Two DNA words have the same canonical form iff they are equal or reverse complements

For DNA words $u$ and $v$ over $\{A, C, G, T\}$, the reverse complement of a word reverses it and
replaces each letter by its Watson–Crick complement ($A \leftrightarrow T$,
$C \leftrightarrow G$), and the canonical form of a word, its unsigned vertex in the bidirected
de Bruijn graph, is the lexicographically smaller (with $A < C < G < T$) of the word and its
reverse complement. Then $u$ and $v$ have the same canonical form if and only if $u = v$ or $u$
is the reverse complement of $v$. No assumption on the lengths is needed.

## Sources

- A. Rahman and P. Medvedev, Genome Research 32 (2022), 1746–1753, Methods, Preliminaries (canonical $k$-mers, the lexicographically smaller of a $k$-mer and its reverse complement, and vertex sides). The equivalence is derived here.
