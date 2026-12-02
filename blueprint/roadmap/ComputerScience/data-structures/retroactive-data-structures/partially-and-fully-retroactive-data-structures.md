# Partially and fully retroactive data structures

A retroactive data structure lets its user insert or delete operations in the past and see the effect of the changed history, rather than only adding operations at the present.

Fix an abstract data type with update and query operations. The data structure records the sequence of updates $U = [u_{t_1}, \dots, u_{t_m}]$, where $u_{t_i}$ is performed at time $t_i$ and $t_1 < t_2 < \dots < t_m$ (at most one operation per time). The state at time $t$ is the state obtained by performing the updates of $U$ with times up to $t$, in order.

- The structure is **partially retroactive** if, besides updates and queries at the present, it supports $\mathrm{Insert}(t, u)$, which inserts the update $u$ into $U$ at time $t$ (when no operation has time $t$), and $\mathrm{Delete}(t)$, which removes the update at time $t$ from $U$. Queries are answered on the present state of the modified history.
- The structure is **fully retroactive** if it also supports $\mathrm{Query}(t, q)$, which answers $q$ on the state at time $t$ of the current history.

A retroactive change at time $t$ potentially affects every later operation: for example, retroactively inserting $\mathrm{insert}(k)$ into a priority queue's history can change which element each later $\mathrm{delete\text{-}min}()$ removes. Costs are stated in terms of $m$, the total number of updates; $r$, the number of updates after the time of the retroactive operation ($t_{m-r} < t \le t_{m-r+1}$); and $n$, the maximum number of elements present at any single time. Only *valid* retroactive operations are allowed, ones after which the history is still legal: a $\mathrm{delete}(k)$ in a dictionary must follow the corresponding $\mathrm{insert}(k)$, and every prefix of a stack's history must contain at least as many pushes as pops.

Retroactivity differs from persistence. A persistent structure lets one query, or branch from, an old version without changing the versions that followed it; a retroactive change instead propagates through all later operations of the single timeline. A fully retroactive structure can be viewed as a partially retroactive version of a persistent one.

## Depends on

None.

## Proof depends on

None.

## Sources

- [E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures", *ACM Transactions on Algorithms* 3(2), Article 13, 2007](https://doi.org/10.1145/1240233.1240236): Section 1.1 (comparison with persistence), Section 2.1 (partial retroactivity: the update list $U$, $\mathrm{Insert}(t,u)$, $\mathrm{Delete}(t)$), Section 2.2 (full retroactivity, $\mathrm{Query}(t, \cdot)$), Section 2.3 (parameters $m$, $r$, $n$) and Section 2.4 (valid operations); Section 5.4 and Fig. 1 for the priority-queue cascade
- [E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures", *ACM Transactions on Algorithms* 3(2), Article 13, 2007, authors' copy — readable copy](https://erikdemaine.org/papers/Retroactive_TALG/paper.pdf)
