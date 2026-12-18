# Size $z$ of the greedy LZ77 factorization

The *LZ77 factorization* of a finite text $T[1..n]$ is $T = f_1 f_2 \cdots f_z$, built greedily from left to right: if the next phrase starts at position $p$, then $f$ is the longest prefix of $T[p..n]$ that also occurs starting at some position $p' < p$ (the occurrence may overlap $f$), or the single letter $T[p]$ if no such prefix is nonempty. In terms of the pages on [earlier occurrences](earlier-occurrence.md), [factorizations](is-factorization.md) and [greedy factorizations](is-greedy-factorization.md): a factorization consists of nonempty phrases, each a single letter or a word that also occurs in $T$ starting at a position before its own start (the occurrence may overlap it, and need not begin at a phrase boundary), and a greedy factorization takes, at each phrase start, a longest prefix with an earlier occurrence if there is one and the next letter otherwise.

Every finite text has a greedy factorization. Its number of phrases, denoted $z(T)$, is the same for every greedy factorization, and the greedy factorization minimizes the number of phrases among all factorizations in which every phrase is either a single letter or has an earlier occurrence: $z(T)$ is at most the number of phrases of every such factorization. The empty text is included, and no finiteness assumption on the alphabet is needed.

## Sources

- Abraham Lempel, Jacob Ziv, "On the Complexity of Finite Sequences", IEEE Transactions on Information Theory 22(1) (1976).
- Dominik Kempa, Nicola Prezza, "At the Roots of Dictionary Compression: String Attractors", STOC (2018), arXiv:1710.10964.
