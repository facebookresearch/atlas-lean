# The finite 1/e bound for the floor cutoff

In the secretary problem with $n \ge 1$ candidates in uniformly random order, let $t = \lfloor n/e \rfloor$ and $r = t + 1$. Then $r \le n$, and the threshold rule that rejects the first $r - 1$ candidates and then hires the first candidate better than all previous ones wins, that is, hires the overall best candidate, with probability $P_r$ at least $1/e - 1/n$, where $P_r = (1 + (r - 1) T_r)/n$ with $T_r = \sum_{j=r}^{n-1} 1/j$ is [the win probability of a threshold rule](../../../Probability/martingales/secretary-problem/win-prob.md).

## Remarks

The expression $P_r$ is [the probability that the threshold rule wins in the random-order model](../../../Probability/martingales/secretary-problem/card-threshold-rule-wins-div-factorial.md), the optimal threshold [maximizes it](../../../Probability/martingales/secretary-problem/win-prob-le-win-prob-optimal-threshold.md), and no rule based on relative ranks that always selects an applicant wins with higher probability ([page](../../../Probability/martingales/secretary-problem/card-rank-rule-wins-div-factorial-le.md)). The win probability of the optimal threshold is [non-increasing in $n$](win-prob-optimal-threshold-le-of-le.md) and [at least $1/e$](exp-neg-one-le-win-prob-optimal-threshol.md), and every threshold rule wins with [probability at most $1/e + 1/n$](win-prob-le-exp-neg-one-add-one-div.md).

The source's claims beyond the statement above. On the relative ranks: "We may take the observations to be the relative ranks, $X_1, X_2, \ldots, X_n$, where $X_j$ is the rank of the $j$th applicant among the first $j$ applicants, rank 1 being best. By assumption 4, these random variables are independent and $X_j$ has a uniform distribution over the integers from 1 to $j$." (Ferguson, Chapter 2, Section 2.1.)

## Sources

- T. Kesselheim, "Algorithms and Uncertainty", University of Bonn, Winter 2025/26, Lecture 10 "Optimal Stopping: Secretary Problem": Theorem 10.1 with the bound at $\tau = \lfloor n/e \rfloor$. <https://thomas-kesselheim.de/lecturenotes/aau/lecturenotes10.pdf>
- T. S. Ferguson, "Optimal Stopping and Applications", Chapter 2 "Finite Horizon Problems", Section 2.1 "The Classical Secretary Problem" (UCLA): the win probability (3) of the threshold rules and the relative ranks. <https://www.math.ucla.edu/~tom/Stopping/sr2.pdf>
