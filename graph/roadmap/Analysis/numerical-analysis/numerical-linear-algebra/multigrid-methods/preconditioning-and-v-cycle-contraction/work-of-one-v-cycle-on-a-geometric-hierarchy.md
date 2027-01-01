# Work of one V-cycle on a geometrically growing hierarchy

When the dimensions of nested spaces grow geometrically and the work on level $i$ is $c N_i$ with $c$ independent of $i$ and $J$, the work of one V-cycle, summed over the levels, is bounded by a constant times the dimension of the finest space.

Let $V_0 \subset V_1 \subset \dots \subset V_J$ be nested finite-dimensional spaces with $N_i = \dim V_i$ and refinement ratio $\gamma > 1$, that is $N_i = \gamma N_{i-1}$ for $1 \le i \le J$, so $N_i = \gamma^{i-J} N_J$. Consider a [V-cycle](symmetric-variational-v-cycle.md) on this hierarchy that does work $c N_i$ on level $i$, for a constant $c > 0$. Its total work $T_V$ satisfies

$$
T_V = c \sum_{i=0}^{J} N_i \le \frac{c}{1 - \gamma^{-1}} \, N_J ,
$$

so one V-cycle costs $O(N_J)$ operations for every fixed $\gamma > 1$.

## Remarks

The source's claims beyond the statement above. Each nonbase W-cycle call invokes the next coarser level twice, so its work satisfies $T_W(i) = c N_i + 2 T_W(i-1)$ and $T_W = c N_J \sum_{k=0}^{J} (2/\gamma)^k$; this is $O(N_J)$ when $\gamma > 2$ and $O(N_J \log N_J)$ when $\gamma = 2$ (Chen, *Introduction to multigrid methods*, §3, pp. 6–7).

## Depends on

- [Symmetric variational V-cycle](symmetric-variational-v-cycle.md)

## Proof depends on

None.

## Related topics

- [Level-independent energy contraction of the symmetric V-cycle](symmetric-v-cycle-energy-contraction.md): the contraction rate per cycle.

## Sources

- L. Chen, *Introduction to multigrid methods*, lecture notes, University of California, Irvine, latest update 23 November 2025, §3 (Multigrid methods), the work of the V-cycle and of the W-cycle, pp. 6–7. <https://www.math.uci.edu/~chenlong/226/MGintroduction.pdf>
