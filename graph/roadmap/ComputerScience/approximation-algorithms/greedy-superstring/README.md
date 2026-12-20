# Greedy superstring approximation

How long can a greedy common superstring be compared with a shortest one? The greedy algorithm repeatedly merges the ordered pair with the longest suffix–prefix overlap. A tie can change the answer on the same input: Tarhio and Ukkonen's three-word example admits both a shortest output and one almost twice as long. The ratio measures string length in an idealized assembly problem, not the accuracy of a genome assembler.

- [Removing a contained input word](removing-a-contained-word.md)
- [Worst-case length ratio of GREEDY](worst-case-length-ratio.md)
- [The Tarhio–Ukkonen lower-bound family](tarhio-ukkonen-family.md)
- [Cycle-cover analysis behind the upper bound](cycle-cover-analysis.md)
- [The Englert–Matsakis–Veselý upper bound](englert-matsakis-vesely-bound.md)
- [The exact-ratio question](exact-ratio-question.md)

## The bounds in the 2026 preprint

In their November 6, 2026 preprint, Chukhin, Gajjala, Harviainen, Kulikov, Mihajlin, Shibata and Smal report two improvements for GREEDY. Theorem 4.1 constructs binary inputs and a permitted execution. The comparison string need not be shortest: the ratio to its length is a **lower bound** on the ratio to the optimum, and that lower bound tends to $12/5$. This is the paper's refutation of the historical factor-two conjecture. In the other direction, Corollary 1.2 gives a factor of $3$ for every greedy execution. These are different bounds, not a determination of the exact ratio. A [factor-two algorithm for shortest common superstring](../polynomial-time-factor-two-shortest-common-superstring.md) that need not follow the greedy rule answers a different question.

## Sources

- J. Tarhio and E. Ukkonen, [*A greedy approximation algorithm for constructing shortest common superstrings*](https://doi.org/10.1016/0304-3975(88)90167-3), Theoretical Computer Science 57 (1988), §2 and Example 7.
- M. Englert, N. Matsakis and P. Veselý, [*Approximation Guarantees for Shortest Superstrings: Simpler and Better*](https://doi.org/10.4230/LIPIcs.ISAAC.2023.29), ISAAC 2023, Theorems 1 and 3 and Appendix A.1.
- N. Chukhin et al., [*The Greedy Superstring Conjecture Is False*](https://arxiv.org/abs/2609.01365v2), arXiv:2609.01365v2, abstract, §§1–2, Corollary 1.2 and Theorem 4.1.
