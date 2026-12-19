# Histories and bridges for a partially retroactive priority queue

Fix a totally ordered key set. An update history $U=(u_1,\ldots,u_m)$ consists of insertions of distinct keys and deletions of the least live key. The queue starts empty. A history is admissible if no deletion is applied to an empty queue. A retroactive edit inserts a new operation at an unused time or removes one existing operation; the result must again be admissible, with each key inserted at most once. A present-time query returns the least live key, or reports an empty queue. Queries do not enter the history.

A cut $i\in\{0,\ldots,m\}$ is immediately after $u_i$ and before $u_{i+1}$, with the evident empty-prefix and end conventions. Write $Q_i$ for the live keys after the first $i$ updates and $Q_{\mathrm{now}}=Q_m$. A new operation at cut $i$ comes after the first $i$ old updates. For an inserted key $k$, write $t_k$ for its insertion position and $d_k$ for its deletion position if it was deleted. The set $D_i=\{k:d_k\text{ exists and }d_k>i\}$ consists of keys deleted in the old suffix after cut $i$. In formulas for an edit, these sets and positions always refer to the **old** history unless explicitly labeled otherwise.

A cut $i$ is a **bridge** if $Q_i\subseteq Q_{\mathrm{now}}$. Both $0$ and $m$ are bridges. Thus one can speak of the last bridge at or before a cut and the first bridge at or after it, even if the cut itself is a bridge.

## Depends on

- [Partially and fully retroactive data structures](partially-and-fully-retroactive-data-structures.md)
- [Replaying retroactive update histories](replaying-retroactive-update-histories.md)

## Proof depends on

None.

## Sources

- [Demaine, Iacono and Langerman, *Retroactive data structures*](https://doi.org/10.1145/1240233.1240236), Sections 2.1–2.4 and 5.4. Cuts here distinguish before and after an update at the same event position.
