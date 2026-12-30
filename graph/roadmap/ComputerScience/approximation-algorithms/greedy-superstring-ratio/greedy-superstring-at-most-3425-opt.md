# GREEDY is a (13 + √57)/6-approximation for shortest superstrings

For a nonempty, [substring-free](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/substring-free.md) list $S$ of strings without repetition, every result $r$ of a [run of GREEDY](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-reaches.md) on $S$ is a [common superstring](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/is-superstring.md) of $S$ of length at most

$$
\frac{13 + \sqrt{57}}{6}\, \mathrm{OPT}(S) \approx 3.425\, \mathrm{OPT}(S),
$$

where $\mathrm{OPT}(S)$ is the [length of a shortest common superstring](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md) of $S$.

## Expansion

Pages needed: the overlap and distance graphs of $S$, with self-loops weighted by proper self-overlaps; the maximum-overlap cycle cover that MGREEDY computes, its cycle-closing edges and the total overlap $o$ of these edges; the source's main inequality $o \le n + \alpha w$ for $\alpha = (1 + \sqrt{57})/6$, where $n = \mathrm{OPT}(S)$ and $w$ is the length of a minimum cycle cover of the distance graph; the culprit cycles and the bound $|r| \le 2n + o_c - w_c$ of Blum, Jiang, Li, Tromp and Yannakakis, where $o_c$ and $w_c$ are the total overlap of the culprit edges and the total length of the culprit cycles, as used for the [4-approximation](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-le-four-opt.md); and the fact that MGREEDY applied to the strings on the culprit cycles returns exactly these cycles.

## Depends on

- [Greedy Reaches](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-reaches.md)
- [Substring Free](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/substring-free.md)
- [Is Superstring](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/is-superstring.md)
- [Opt Length](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md)

## Proof depends on

None.

## Sources

- M. Englert, N. Matsakis and P. Veselý, *Improved approximation guarantees for shortest superstrings using cycle classification by overlap to length ratios*, in Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022), 317–330, doi:[10.1145/3519935.3520001](https://doi.org/10.1145/3519935.3520001) (not read; unverified); read in arXiv:2111.03968v1: Theorem 1.1, p. 2; the definitions of §2, pp. 2–4; inequality (1), §3, p. 4, and its use for GREEDY through inequalities (2) and (4), §3.1, pp. 4–5, where the bounds (2) and (3) are credited to Blum, Jiang, Li, Tromp and Yannakakis. <https://arxiv.org/abs/2111.03968v1>
