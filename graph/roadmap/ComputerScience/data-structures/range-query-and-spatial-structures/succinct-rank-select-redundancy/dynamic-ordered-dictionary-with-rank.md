# Dynamic ordered dictionary with rank and select

A *dynamic rank/select dictionary* (dynamic fully indexable dictionary) maintains a set $S \subseteq [U] = \{0, \dots, U-1\}$ under $\mathrm{insert}(x)$ for $x \in [U] \setminus S$, $\mathrm{delete}(x)$ for $x \in S$, $\mathrm{rank}(x) = |\{y \in S : y < x\}|$ and $\mathrm{select}(i)$, which returns the $i$-th smallest element of $S$ if it exists. With $n = |S|$ the current size, any such structure needs at least $\lceil \log_2 \binom{U}{n} \rceil$ bits, and a structure using $\lceil \log_2 \binom{U}{n} \rceil + R$ bits has *redundancy* $R$. So $R \ge 0$ for every such structure, while [Redundancy of a dictionary](../../hashing/stable-and-tiny-pointer-hash-tables/redundancy.md) defines the difference $s - \lceil \log_2 \binom{U}{n} \rceil$ for every number $s$ of bits, negative when $s$ is below the bound.

## Depends on

- [Information-theoretic lower bound for dictionaries](../../hashing/stable-and-tiny-pointer-hash-tables/info-bound-le.md)
- [Information-theoretic space bound of a dictionary](../../hashing/stable-and-tiny-pointer-hash-tables/information-theoretic-space-and-redundancy.md)
- [Redundancy of a dictionary](../../hashing/stable-and-tiny-pointer-hash-tables/redundancy.md)

## Sources

- William Kuszmaul, Jingxun Liang, Renfei Zhou, "Succinct Dynamic Rank/Select: Bypassing the Tree-Structure Bottleneck", SODA (2026), arXiv:2510.19175v1 (the version read), §1 (p. 1), for the space bound and the redundancy.
- Paul F. Dietz, "Optimal Algorithms for List Indexing and Subset Rank", WADS (1989).
