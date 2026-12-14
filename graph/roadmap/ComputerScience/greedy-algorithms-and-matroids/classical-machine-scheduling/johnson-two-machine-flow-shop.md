# Johnson's rule for two-machine flow shop

Johnson's rule solves the two-machine flow shop: process first the jobs whose first operation is no longer than their second, by increasing first operation, then the remaining jobs by decreasing second operation; this order minimizes the makespan.

**Theorem (Johnson, 1954).** Let $n \ge 1$ jobs be given, job $j$ consisting of an operation of length $a_j \ge 0$ on machine $1$ followed by an operation of length $b_j \ge 0$ on machine $2$ (real numbers). For a permutation $\sigma$ of $\{1, \dots, n\}$, the *permutation schedule* processes the jobs in the order $\sigma(1), \dots, \sigma(n)$ on both machines, each operation starting as early as possible; its makespan is

$$
C(\sigma) = \max_{1 \le k \le n} \Bigl( \sum_{i=1}^{k} a_{\sigma(i)} + \sum_{i=k}^{n} b_{\sigma(i)} \Bigr) .
$$

Let $\sigma_J$ list first the jobs with $a_j \le b_j$ in nondecreasing order of $a_j$, then the jobs with $a_j > b_j$ in nonincreasing order of $b_j$ (ties in any order). Then $C(\sigma_J) = \min_{\sigma} C(\sigma)$, the minimum over all permutations, and $\sigma_J$ is computed with $O(n \log n)$ comparisons.

## Expansion

The makespan formula follows by induction on the number of scheduled jobs: machine $2$ starts job $\sigma(k)$ at the maximum of the completion time of $\sigma(k)$ on machine $1$ and the completion of $\sigma(k-1)$ on machine $2$. The optimality proof is an exchange argument: if $i$ immediately precedes $j$ in $\sigma$, swapping them changes only the two terms of the maximum indexed by their positions, and the swap does not increase $C(\sigma)$ whenever $\min(a_j, b_i) \le \min(a_i, b_j)$. One checks that $\sigma_J$ is a permutation in which every adjacent pair satisfies $\min(a_i, b_j) \le \min(a_j, b_i)$, and that any permutation can be transformed into $\sigma_J$ by adjacent swaps that never increase the makespan (bubble sort with respect to the order defining $\sigma_J$), so $C(\sigma_J) \le C(\sigma)$ for every $\sigma$. It is also classical that for two machines some optimal schedule among all feasible schedules uses the same order on both machines, so $\sigma_J$ is optimal among all schedules.

A formalization needs the makespan formula for permutation schedules, the adjacent-swap inequality, and the sorting argument that reaches $\sigma_J$ by non-increasing swaps.

Key unstated prerequisites needed before this node is ready for formalization:

- Recurrence for completion times in a two-machine permutation schedule and the resulting closed formula for $C(\sigma)$.
- Adjacent interchange lemma: swapping adjacent jobs $i, j$ with $\min(a_j, b_i) \le \min(a_i, b_j)$ so that $j$ comes first does not increase the makespan.
- Consistency of Johnson's order: the order defining $\sigma_J$ satisfies the hypothesis of the interchange lemma for every pair it orders.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. M. Johnson, "Optimal two- and three-stage production schedules with setup times included", Naval Research Logistics Quarterly 1(1) (1954), 61–68, [https://doi.org/10.1002/nav.3800010110](https://doi.org/10.1002/nav.3800010110) (main result: the two-stage ordering rule minimizing total elapsed time).
