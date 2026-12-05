# Prepending the block count

Suppose each count in $\{0,\ldots,n\}$ is represented by a
 distinct block of an alphabet $X$. On lists of at most $n$ blocks, prepending the corresponding
 count block gives a bounded prefix-free encoding with bound $n+1$, including the header block.
 The empty list is encoded as the single block representing $0$.

This is the one-block length-header example of Bellare, Canetti and Krawczyk (FOCS 1996),
Sections 3–4.
