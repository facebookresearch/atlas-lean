# An inserted delete-min removes the minimum at the next bridge

Insert a delete-min at cut $i$ of an old [priority-queue history](retroactive-priority-queue-history.md), assuming the modified history is admissible. Let $r$ be the first bridge of the old history at or after $i$. The modified present set is $Q_{\mathrm{now}}\setminus\{z\}$, where $z=\min Q_r$. The minimum exists for an admissible edit, including when $r=i$.

## Proof sketch

The extra deletion removes $x=\min Q_i$. The rest of the new history is a common suffix replay starting with that one key missing. If $x$ is absent from the old present set, the [missing-key cascade](priority-queue-missing-key-cascade.md) locates the missing present key as the minimum at the first bridge. If $x$ survives in the old present set, no larger key live with it at cut $i$ can be deleted later: it would have to wait for $x$ to be deleted first. Hence $i$ itself is a bridge and its minimum is $x$, the key that stays missing through the common suffix.

## Depends on

- [Histories and bridges for a partially retroactive priority queue](retroactive-priority-queue-history.md)

## Proof depends on

- [A missing key propagates to the first bridge it reaches](priority-queue-missing-key-cascade.md)

## Sources

- [Demaine, Iacono and Langerman, *Retroactive data structures*](https://doi.org/10.1145/1240233.1240236), Section 5.4, Lemma 8.
