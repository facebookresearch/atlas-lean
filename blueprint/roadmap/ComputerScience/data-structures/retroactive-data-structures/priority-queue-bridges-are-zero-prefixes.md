# Bridges are zero prefixes of the signed priority-queue history

For an admissible [priority-queue history](retroactive-priority-queue-history.md), assign to an insertion of $k$ weight $0$ if $k\in Q_{\mathrm{now}}$ and $+1$ otherwise. Give every deletion weight $-1$. If $s_i$ is the sum of the first $i$ weights, then

$$s_i=|Q_i\setminus Q_{\mathrm{now}}|.$$

In particular, the prefix sums are nonnegative and the bridges are exactly the cuts with $s_i=0$. At a bridge $i$, the live set is precisely $\{k:t_k\le i\}\cap Q_{\mathrm{now}}$.

## Proof sketch

Every deletion removes a key absent from $Q_{\mathrm{now}}$, because keys are inserted only once. Thus $s_i$ counts insertions of such keys up to cut $i$, minus the number of those keys already deleted by then. This is exactly the number still live at that cut. A key in $Q_{\mathrm{now}}$ that was inserted by cut $i$ cannot have been deleted in the meantime, so it belongs to $Q_i$. At a bridge, this accounts for all of $Q_i$.

## Depends on

- [Histories and bridges for a partially retroactive priority queue](retroactive-priority-queue-history.md)

## Proof depends on

- [Histories and bridges for a partially retroactive priority queue](retroactive-priority-queue-history.md)

## Sources

- [Demaine, Iacono and Langerman, *Retroactive data structures*](https://doi.org/10.1145/1240233.1240236), Section 5.4, proof of Theorem 9.
