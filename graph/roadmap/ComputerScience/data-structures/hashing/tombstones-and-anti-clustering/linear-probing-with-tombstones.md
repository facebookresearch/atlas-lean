# Linear probing with tombstones and periodic rebuilds

Let $n \ge 1$, let keys have decidable equality, let $h$ be a hash function from keys to $\mathbb N$, and let $R \ge 1$. A *linear-probing table with tombstones* has $n$ circular slots; a slot is free, holds a key, or holds a *tombstone*. The probe sequence of a key $u$ is $h(u), h(u)+1, \dots, h(u)+n-1 \pmod n$ ([linear probe](../open-addressing/linear-probe.md)); a table is [valid](valid.md) when its keys are distinct and each is reached in its probe sequence before any free slot.

- A [query](query.md) for $u$ scans the probe sequence until it finds $u$ or a free slot, treating tombstones and other keys as non-matching, and fails after $n$ slots.
- A deletion of a stored key $u$ replaces $u$ by a tombstone; deleting a key that is not stored fails.
- An [insertion](insert.md) of a key $u$ that is not stored scans from $h(u)$ and stores $u$ in the first slot that is free or holds a tombstone; inserting a stored key, or finding no such slot, fails.
- The table is [rebuilt](rebuilt.md) after every $R$ successful insertions ([periodic step](periodic-step.md)): the stored keys are reinserted, in some order without repetition, into the all-free table, which leaves the same keys, no tombstones and a valid table. A counter of successful insertions since the last rebuild drives this; a state whose counter is already at least $R$ is rejected, and a failed operation has no next state.

The model consists of such a transition function, for some rebuilding routine that rebuilds every valid table ([implements](implements.md)), together with two predicates:

- the *classical period* at load factor $1 - 1/x$, for $x \ge 1$, is $R = n/(2x)$ exactly ([classical period](classical-period.md));
- a workload [hovers](hovers.md) at load factor $1 - 1/x$ when the calls alternate insertions and deletions (starting with either), every call succeeds, every state is valid with its counter below $R$, and every even-numbered state holds exactly $(1 - 1/x)n$ keys ([at load](at-load.md)).

These exact equalities restrict the parameters to integral populations and periods.

## Sources

- Michael A. Bender, Bradley C. Kuszmaul, William Kuszmaul, "Linear Probing Revisited: Tombstones Mark the Demise of Primary Clustering", FOCS (2021), arXiv:2107.01250.
- Donald E. Knuth, "The Art of Computer Programming, Volume 3: Sorting and Searching", 2nd ed., Addison-Wesley (1998).
