# Removing a past delete-min adds the old suffix maximum

In an admissible [priority-queue history](retroactive-priority-queue-history.md), remove a delete-min at position $j$. The modified present set is $Q_{\mathrm{now}}\cup\{z\}$, where $z=\max D_{j-1}$. This set of deleted keys is nonempty because it includes the key removed by the omitted operation itself.

## Proof sketch

Just after the place of the omitted operation, the modified queue has exactly one extra key: the old queue removed its minimum $a$, while the modified queue kept it. For the common suffix after position $j$, replace the prefix in both histories by one insertion of each key in $Q_j$. It realizes the same old starting state, and none of these keys is inserted in the suffix. In the edited history then insert $a$ at that cut: it is not in $Q_j$ and is not inserted in the suffix either. The [retroactive insertion formula](priority-queue-retroactive-insert-key.md) gives the maximum of $a$ and the keys deleted by the old replay after cut $j$. These are exactly the keys in $D_{j-1}$. Omitting the deletion does not cause a later deletion on an empty queue, since the modified queue has one more key throughout the common suffix.

## Depends on

- [Histories and bridges for a partially retroactive priority queue](retroactive-priority-queue-history.md)

## Proof depends on

- [A retroactive key insertion adds a suffix maximum to the present queue](priority-queue-retroactive-insert-key.md)

## Sources

- [Demaine, Iacono and Langerman, *Retroactive data structures*](https://doi.org/10.1145/1240233.1240236), Section 5.4, Corollary 1.
