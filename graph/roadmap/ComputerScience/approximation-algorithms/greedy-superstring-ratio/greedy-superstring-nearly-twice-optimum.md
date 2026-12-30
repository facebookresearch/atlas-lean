# GREEDY can return superstrings nearly twice as long as the optimum

For $k \ge 1$ let $S_k$ be the list of the three strings $c(ab)^k$, $(ba)^k$ and $(ab)^k c$ over the alphabet $\{a, b, c\}$. The string $c(ab)^{k+1}c$ is a shortest common superstring of $S_k$, and for every choice of results $r_k$ of [runs of GREEDY](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-reaches.md) on $S_k$,

$$
\lim_{k \to \infty} \frac{|r_k|}{\mathrm{OPT}(S_k)} = 2,
$$

with $\mathrm{OPT}(S_k)$ the [length of a shortest common superstring](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md).

## Expansion

The proof is in Blum, Jiang, Li, Tromp and Yannakakis (STOC 1991), not read here; Englert, Matsakis and Veselý state the example without proof in their §1, footnote 1, p. 2, and credit it there.

## Remarks

The source's claims beyond the statement above. On $S_k$ the first step of GREEDY merges $c(ab)^k$ with $(ab)^k c$, and no tie arises (§1, footnote 1, p. 2). For the list $ab^k$, $b^{k+1}$, $b^k a$, credited to Tarhio and Ukkonen, one choice among tied pairs gives a shortest superstring and another a superstring whose length divided by the optimum tends to $2$ (§1, p. 2).

## Depends on

- [Greedy Reaches](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-reaches.md)
- [Opt Length](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md)
- [Is Superstring](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/is-superstring.md)

## Proof depends on

Dependencies not recorded.

## Sources

- M. Englert, N. Matsakis and P. Veselý, *Improved approximation guarantees for shortest superstrings using cycle classification by overlap to length ratios*, in Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022), 317–330, doi:[10.1145/3519935.3520001](https://doi.org/10.1145/3519935.3520001) (not read; unverified); read in arXiv:2111.03968v1: §1, footnote 1, p. 2, for the list $S_k$, its shortest superstring $c(ab)^{k+1}c$ and the ratio tending to $2$ without ties, and §1, p. 2, for the lower bound $2$ on the ratio of GREEDY and the example of Tarhio and Ukkonen. <https://arxiv.org/abs/2111.03968v1>
- A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, *Linear approximation of shortest superstrings*, in Proceedings of the 23rd Annual ACM Symposium on Theory of Computing (STOC 1991), 328–336, for the list $S_k$, as credited by Englert, Matsakis and Veselý, §1, footnote 1, p. 2 (not read; unverified).
