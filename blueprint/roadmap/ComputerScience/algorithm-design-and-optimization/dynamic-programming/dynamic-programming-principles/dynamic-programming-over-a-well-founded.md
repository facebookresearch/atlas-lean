# Dynamic programming over a well-founded subproblem order

Let $\mathcal{P}$ be a finite set of subproblems with a well-founded dependency relation $\prec$, and for each $s \in \mathcal{P}$ let $F_s$ compute a value from the values of the subproblems $s' \prec s$. Then the recurrence $V(s) = F_s((V(s'))_{s' \prec s})$ has a unique solution $V$; bottom-up evaluation in any topological order of $\prec$ and top-down evaluation with memoization both return $V(s)$ for every $s$; and under a cost model that charges the evaluation of each $F_s$ and nothing else, bottom-up evaluation along a topological order that lists each subproblem once costs exactly $\sum_{s \in \mathcal{P}} \mathrm{cost}(F_s)$, while top-down evaluation of $V(s_0)$ from an empty memo table costs exactly the same sum restricted to the subproblems reachable from $s_0$ under $\prec$ ($s_0$ and the subproblems it depends on, directly or not), each counted once.

## Depends on

- [Cost-instrumented computations](../../../algorithmic-models-and-classical-problems/distribution-sorting-and-searching/algorithm-analysis-models/cost-instrumented-computations.md)

## Sources

- J. Erickson, *Algorithms*, 1st ed., 2019, <https://jeffe.cs.illinois.edu/teaching/algorithms/>
- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 4th ed., MIT Press, 2022
