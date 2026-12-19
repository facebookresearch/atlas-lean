# Exact dynamic program for knapsack over non-dominated pairs

Consider the 0–1 knapsack problem with items $1, \dots, n$ of positive integer sizes $s_i$ and nonnegative integer values $v_i$ with $V = \sum_{i=1}^n v_i \ge 1$, and a positive integer capacity $B$ with $s_i \le B$ for every item. A pair $(t, w)$ *dominates* a pair $(t', w')$ if $t \le t'$ and $w \ge w'$.

The dynamic program builds lists $A(1), \dots, A(n)$ of pairs $(t, w)$, each indicating a set $S \subseteq \{1, \dots, j\}$ with $\sum_{i \in S} s_i = t \le B$ and $\sum_{i \in S} v_i = w$. It starts from $A(1) = \{(0, 0), (s_1, v_1)\}$; for $j = 2, \dots, n$ it sets $A(j)$ to $A(j-1)$ together with the pairs $(t + s_j, w + v_j)$ for $(t, w) \in A(j-1)$ with $t + s_j \le B$, and then removes the dominated pairs from $A(j)$. It returns the set indicated by a pair of $A(n)$ of maximum value $w$.

For every feasible set $S \subseteq \{1, \dots, j\}$ (one with $\sum_{i \in S} s_i \le B$), the list $A(j)$ contains a pair that dominates $\bigl(\sum_{i \in S} s_i, \sum_{i \in S} v_i\bigr)$; so the returned set is feasible and has the maximum total value $\max\{\sum_{i \in S} v_i : S \subseteq \{1, \dots, n\},\ \sum_{i \in S} s_i \le B\}$. Each list has at most $\min(B, V) + 1$ pairs, and the algorithm runs in time $O(n \min(B, V))$.

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, electronic web edition, <https://www.designofapproxalgs.com/>, §3.1 (pp. 65–68): the problem with positive integer sizes, values and capacity and $s_i \le B$, domination, Algorithm 3.1, which returns "the pair (t, w) from A(n) of maximum value as our solution", the invariant and Theorem 3.1 (correctness), the bounds $B + 1$ and $V + 1$ on the list lengths, and "Algorithm 3.1 takes O(n min(B, V)) time"; and Algorithm 3.2 with the proof of Theorem 3.5, which run Algorithm 3.1 on the nonnegative rounded values $v_i' = \lfloor v_i/\mu \rfloor$ and use that the set it returns is optimal for them.
