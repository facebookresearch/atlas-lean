# A previous bridge identifies the maximum key deleted after a cut

Let $\ell$ be the last bridge at or before cut $i$ of an admissible [priority-queue history](retroactive-priority-queue-history.md). Then

$$\max D_i=\max\{k:t_k>\ell,\ k\notin Q_{\mathrm{now}}\},$$

with each maximum interpreted as absent if its set is empty. Equality concerns the maxima, not necessarily the sets.

## Proof sketch

Every key deleted after $i$ and inserted by $\ell$ would be live at $\ell$ and absent at the end, contradicting the bridge. Thus $D_i$ is a subset of the set on the right. Suppose that set is nonempty and its greatest key $a$ is not in $D_i$. The deletion of $a$ is at some position $d$ with $\ell<d\le i$. Cut $d$ is not a bridge, so after that deletion there is still a live key $b\notin Q_{\mathrm{now}}$. This key was live just before the deletion as well, so $b>a$ by the delete-min rule and distinctness. It had to be inserted after $\ell$, since otherwise it would have been live at the bridge $\ell$. This contradicts maximality of $a$. Consequently a nonempty right-hand set has its maximum in $D_i$; if it is empty, both sets are empty.

## Depends on

- [Histories and bridges for a partially retroactive priority queue](retroactive-priority-queue-history.md)

## Proof depends on

- [Histories and bridges for a partially retroactive priority queue](retroactive-priority-queue-history.md)

## Sources

- [Demaine, Iacono and Langerman, *Retroactive data structures*](https://doi.org/10.1145/1240233.1240236), Section 5.4, Lemma 7.
