# One kinetic tournament failure is repaired along one path

Suppose the current certificate at node $v$ of a kinetic tournament has the earliest finite failure time $t$. Recompute the winner and certificate at $v$ using the order at $t$. If the winner changes, do the same at its parent, and continue upward only while the winner changes. This restores all certificates for the order immediately after the event, using at most $\lceil\log_2 n\rceil$ node visits, comparisons and certificate refreshes. These are counts of local operations, not a bound on the running time of an unspecified priority queue or arithmetic implementation.

Until $t$, the previous state remains correct because no current comparison changes its order. At $t$ the contenders in the two children of $v$ are still their child winners: any simultaneous change in a child would give a different pair crossing at $t$. Recomputing $v$ uses the new order of its two contenders. The only other certificate whose operands can have changed next is that of its parent. Recompute that certificate even if the parent's winner stays the same; in that case the next ancestor sees the same contender as before and needs no change. All off-path certificates remain valid. With one current event entry per relevant certificate, all changed entries are removed or replaced by their next strictly future crossing, or by no finite time. Repeating from the initialized state maintains the root maximum throughout the motion.

## Depends on

- [Kinetic tournament for affine trajectories](kinetic-tournament.md)

## Proof depends on

- [Valid tournament certificates determine the subtree winners](kinetic-tournament-winner-invariant.md)
- [Kinetic tournament certificates are compact and local](kinetic-tournament-certificate-locality.md): the tree-height bound.

## Sources

- L. J. Guibas, "Kinetic data structures: a state of the art report", §5, "An example KDS". <https://doi.org/10.1201/9781439863886-22>
- [J. Basch, L. J. Guibas and J. Hershberger, "Data Structures for Mobile Data", *Journal of Algorithms* 31(1):1–28, 1999](https://doi.org/10.1006/jagm.1998.0988), §1.1: winner changes propagate along a path, with a constant number of deschedulings and reschedulings per level.
