# The finite iCGS bisimilarity problem

An instance consists of two iCGS $G,G'$ over the same players $I$ and atoms $P$, together with a specified coalition $A\subseteq I$. The question is whether $G$ and $G'$ are $A$-bisimilar at their initial states, using histories of unbounded finite length.

**Finite input convention for this page.** Both games have finitely many states. Their state and action sets may differ. The shared sets $I$ and $P$ are also finite and given as part of the input. Use the indices $1,\ldots,r$ for each set of size $r$, with no indices for $r=0$. Write each integer $r\ge 0$ as $1^r0$. Write each subset or relation as its membership bits in lexicographic order of the indices, including joint actions ordered by their coordinates in player order. Concatenate:

1. The sizes of $I$ and $P$, then the bits of $A$ in $I$.
2. For $G$, then for $G'$, the state count, action count and initial state index, followed by the tables for indistinguishability, availability, transitions and labels, in that order. The respective index tuples are $(i,s,t)$, $(i,s,a_i)$, $(s,a,t)$ and $(s,p)$ for players $i$, states $s,t$, actions $a_i$, joint actions $a$ and atoms $p$.

An empty table has no bits. In particular, when $I$ is empty the transition table still uses the single empty joint action. For numeric input, prefix the word by a single $1$ and read it in binary. Reject $0$, malformed codes and codes violating the iCGS conditions. The paper specifies the decision question, not this choice of code.

## Depends on

- [Concurrent games with imperfect information and protocols](imperfect-information-concurrent-games.md)
- [Common knowledge on histories with perfect recall](common-knowledge-of-histories.md)
- [History-based alternating bisimulation](history-based-alternating-bisimulation.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

None.

## Sources

- F. Belardinelli, C. Dima, V. Malvone and F. Tiplea, *A Hennessy-Milner Theorem for ATL with Imperfect Information*, Proceedings of the 35th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2020), pp. 181–194, [doi:10.1145/3373718.3394784](https://doi.org/10.1145/3373718.3394784) (not read; unverified).
- Locators from [arXiv:2006.15000v1](https://arxiv.org/pdf/2006.15000v1) (2020), which was read: abstract (finite inputs), §2, Definition 2 (data), §3, Definition 6 (relation), and §6, Theorem 5 and the reduction for a specified coalition, PDF pp. 1, 4, 8, 19 and 24–25.
