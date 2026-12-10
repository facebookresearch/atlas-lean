# Construction sequences

A **construction sequence** on a finite vertex set $V$ maintains a partition $\mathcal P$ of $V$: its parts are nonempty, pairwise disjoint sets whose union is $V$. The unordered pairs of distinct vertices, $\binom{V}{2}$, are partitioned into pairs resolved as edges ($E^+$), pairs resolved as non-edges ($E^-$), and unresolved pairs ($U$). Initially every part is a singleton and every pair is unresolved.

Each step performs exactly one operation:

1. **Merge:** replace two distinct parts $A,B$ by $A\cup B$, without changing any pair's status.
2. **Resolve positively:** choose two current parts $A,B$, possibly equal, and move every unresolved pair with one endpoint in $A$ and the other in $B$ from $U$ to $E^+$.
3. **Resolve negatively:** make the same choice but move those pairs from $U$ to $E^-$ instead.

A resolution leaves the partition and all previously resolved pairs unchanged. In the final state the partition has one part and $U$ is empty. The sequence constructs $G=(V,E)$ if its final positive pairs are precisely $E$.

For a partition $\mathcal P$ of $V$, a set of resolved pairs $R\subseteq\binom{V}{2}$, and $r\in\mathbb N\cup\{\infty\}$, a part is **$r$-reachable** from $v$ if it contains the endpoint of a path of length at most $r$ starting at $v$ in $(V,R)$. The length-zero path counts the part containing $v$; at $r=\infty$ the reachable parts are those meeting the connected component of $v$. The **state width** $w_r(\mathcal P,R)$ is the maximum, over vertices $v$, of the number of parts $r$-reachable from $v$.

At state $t$, write $\mathcal P_t$ for the current partition and $R_t=E_t^+\cup E_t^-$ for the set of all pairs resolved by then. Paths in $(V,R_t)$ can therefore use resolved non-edges as well as resolved edges. The **radius-$r$ width** of the construction sequence is the maximum of $w_r(\mathcal P_t,R_t)$ over all its states, including the initial state. On one vertex that state is already final and has width $1$ at every radius.

## Depends on

## Proof depends on

## Sources

- Jan Dreier and Szymon Toruńczyk, “Merge-width and First-Order Model Checking,” STOC 2025, 1944–1955, [doi:10.1145/3717823.3718259](https://doi.org/10.1145/3717823.3718259). Full version: [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), §1, boxed definition “Merge-width” and Remark 1.1(1); §3.1, the paragraph preceding Definition 3.1, for reachability and state width.
