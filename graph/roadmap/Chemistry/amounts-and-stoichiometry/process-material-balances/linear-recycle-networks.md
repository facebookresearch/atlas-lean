# Linear recycle networks

Consider a steady, nonreactive finite network of process units, with the flows of one species in common units. For an edge
$e = (j \to i)$, unit $j$ returns the fraction $r_e \ge 0$ of its throughput $x_j$ to unit $i$; no upper bound on the sum of outgoing return fractions at a unit is required, and $1 - \sum_{e \text{ from } j} r_e$ multiplies $x_j$ in the terminal flow sum. Let
$f \in \mathbb{R}^n_{\ge 0}$ be the fresh feeds and $K_{ij} = \sum_{e = (j \to i)} r_e$. Then:

1. the unit balances are equivalent to $x = f + Kx$;
2. if the spectral radius of $K$ is below $1$, then $I - K$ is invertible, $x = (I - K)^{-1} f$ is the unique solution, and
   $x \ge 0$ because $(I - K)^{-1}$ has nonnegative entries;
3. the terminal flows add up to the fresh feed: $\sum_j \bigl(1 - \sum_{e \text{ from } j} r_e\bigr) x_j = \sum_i f_i$.

Part 3 follows by summing $x - Kx = f$, since the column sums of $K$ are the fractions returned by each unit.

**Remark.** The spectral-radius bound is sufficient, not necessary, for a particular feed to admit a nonnegative solution.
For example, one unit returning its full throughput to itself with zero fresh feed has $K = [1]$ and spectral radius $1$.
Its throughput $x = 1$ still satisfies the balance $1 = 0 + 1 \cdot 1$.

## Sources

- *Introduction to Chemical Engineering Processes*, Wikibooks, chapter "How to Analyze a Recycle System" (splitter balances with equal composition of the outlets), <https://en.wikibooks.org/wiki/Introduction_to_Chemical_Engineering_Processes/How_to_Analyze_a_Recycle_System>.
