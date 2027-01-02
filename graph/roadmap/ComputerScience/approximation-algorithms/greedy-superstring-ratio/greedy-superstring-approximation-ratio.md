# Approximation ratio of the greedy superstring algorithm

Determine the approximation ratio of the greedy shortest-superstring algorithm, which at each step merges two of the current strings with the largest overlap: the supremum of $|r| / \mathrm{OPT}(S)$ over all nonempty [substring-free](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/substring-free.md) lists $S$ of nonempty strings without repetition and all results $r$ of [runs of GREEDY](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-reaches.md) on $S$, ties being broken arbitrarily, where $\mathrm{OPT}(S)$ is the [length of a shortest common superstring](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md) of $S$. This is an idealized assembly question, not a guarantee for a modern genome assembler.

## What would settle it

Prove an upper bound on the supremum together with a family of instances whose ratios approach it, or determine the supremum exactly.

## Status

The cited sources pose this as an open question in the versions cited; this page does not certify its present status.

In refereed work, [GREEDY can return superstrings nearly twice as long as the optimum](greedy-superstring-nearly-twice-optimum.md), so the ratio is at least $2$, and [GREEDY is a (13 + √57)/6-approximation](greedy-superstring-at-most-3425-opt.md), so the ratio is at most $(13 + \sqrt{57})/6 \approx 3.425$, improving the bound $3.5$ of Kaplan and Shafrir (Inf. Process. Lett. 93 (2005), 13–17) (not read; unverified), which improved the bound $4$ of [Blum, Jiang, Li, Tromp and Yannakakis](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-le-four-opt.md). Tarhio and Ukkonen conjectured that the ratio is $2$.

Chukhin et al. (preprint) refute that conjecture: they construct instances whose ratio tends to $2.4$, and they show that every result of the greedy algorithm has length at most three times the optimum. Their abstract also reports a later upper bound of $3.396$ by Englert, Matsakis and Veselý (not read; unverified). Another algorithm with a better ratio would not determine the ratio of the greedy algorithm itself.

This page records the cited research question and asserts no theorem or present-status certification.

## Depends on

- [Greedy Reaches](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-reaches.md)
- [Substring Free](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/substring-free.md)
- [Opt Length](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md)

## Sources

- Nikolai Chukhin et al., *The Greedy Superstring Conjecture Is False*, arXiv:2609.01365v2 (2026), abstract. <https://arxiv.org/abs/2609.01365v2>
- M. Englert, N. Matsakis and P. Veselý, *Improved approximation guarantees for shortest superstrings using cycle classification by overlap to length ratios*, in Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022), 317–330, doi:[10.1145/3519935.3520001](https://doi.org/10.1145/3519935.3520001) (not read; unverified); read in arXiv:2111.03968v1: the abstract and §1, pp. 1–2, for the greedy algorithm with ties broken arbitrarily, the conjecture of Tarhio and Ukkonen, the bounds and their history; §2, p. 2, for the reduction to substring-free inputs. <https://arxiv.org/abs/2111.03968v1>
