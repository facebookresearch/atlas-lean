# Construction sequences

A **construction sequence** on a finite vertex set $V$ maintains a partition $\mathcal P$ of $V$ and three disjoint sets partitioning $\binom{V}{2}$: the pairs resolved as edges ($E^+$), the pairs resolved as non-edges ($E^-$), and the unresolved pairs ($U$). Initially every part is a singleton and every pair is unresolved.

Each step performs exactly one operation:

1. **Merge:** replace two distinct parts $A,B$ by $A\cup B$, without changing any pair's status.
2. **Resolve positively:** choose two current parts $A,B$, possibly equal, and move every unresolved pair with one endpoint in $A$ and the other in $B$ from $U$ to $E^+$.
3. **Resolve negatively:** make the same choice but move those pairs from $U$ to $E^-$ instead.

A resolution leaves the partition and all previously resolved pairs unchanged. In the final state the partition has one part and $U$ is empty. The sequence constructs $G=(V,E)$ if its final positive pairs are precisely $E$.

For $r\in\mathbb N\cup\{\infty\}$, the **radius-$r$ width** of the construction sequence is the maximum of $w_r(\mathcal P,E^+\cup E^-)$ over its states. Thus paths run through *both* kinds of resolved pairs; the count is of parts in the current partition, not of vertices or of edges in the finished graph.

## Depends on

- [Merge-width: radius reachability and the width of a state](../merge-width.md)

## Proof depends on

## Sources

- Jan Dreier and Szymon Toruńczyk, “Merge-width and First-Order Model Checking,” STOC 2025, 1944–1955, [doi:10.1145/3717823.3718259](https://doi.org/10.1145/3717823.3718259). Full version: [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), §1, boxed definition “Merge-width” and Remark 1.1; §3.1 for the radius $r=\infty$.
