# The Englert–Matsakis–Veselý upper bound for GREEDY

Let $S$ be a finite nonempty set of nonempty strings over a finite alphabet, no one a substring of another. Let $g$ be any output of repeatedly merging an ordered pair of distinct current strings with maximum suffix–prefix overlap, breaking ties arbitrarily. If $\mathrm{OPT}(S)$ is the minimum length of a string containing all members of $S$ as contiguous substrings, then

$$
|g|\le \frac{\sqrt{67}+2}{3}\,\mathrm{OPT}(S).
$$

Thus the worst-case length ratio of GREEDY is at most $(\sqrt{67}+2)/3$. The bound is on output length, not on the number of symbols saved by merging.

## Depends on

- [Worst-case length ratio of GREEDY](worst-case-length-ratio.md)
- [Outputs of a greedy execution](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-reaches.md)
- [Substring-free input](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/substring-free.md)
- [Length of a shortest common superstring](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md)

## Proof depends on

- [Cycle-closing overlap estimate and its application to the culprit cycles of GREEDY](cycle-cover-analysis.md)

## Sources

- M. Englert, N. Matsakis and P. Veselý, [*Approximation Guarantees for Shortest Superstrings: Simpler and Better*](https://doi.org/10.4230/LIPIcs.ISAAC.2023.29), ISAAC 2023, §1, Theorem 1; Appendix A.1 derives the bound from Theorem 3.
