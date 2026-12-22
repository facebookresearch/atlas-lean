# A missing key propagates to the first bridge it reaches

In an admissible [priority-queue history](retroactive-priority-queue-history.md), compare the old replay from cut $i$ with a replay of the same suffix from the state $Q_i\setminus\{x\}$, where $x\in Q_i$. Suppose the second replay is admissible. At the end it lacks exactly one key $z$ of $Q_{\mathrm{now}}$. If $x$ survives in the old present set, then $z=x$. Otherwise $z$ is the minimum live key at the first old bridge at or after cut $i$.

## Proof sketch

At every common update the smaller state is the old state minus one key. Common insertions do not change the missing key. At a deletion where the missing key is not the old minimum, both replays delete the old minimum, leaving the same missing key. When the missing key is the old minimum, the smaller state deletes the next least key; this becomes the new missing key. Admissibility ensures this next key exists. Thus the missing key changes only when the old replay deletes it. If the initial missing key survives in the old replay, it stays missing to the end.

Otherwise, the current missing key witnesses a non-bridge at every cut until it first becomes a key $z\in Q_{\mathrm{now}}$. At that transition, the old replay has just deleted its least key and $z$ is the new least key in the old state. Any larger key still live then must survive to the present too: a future old deletion of a larger key would have to delete $z$ first. This cut is therefore a bridge, the first one at or after cut $i$. The missing key remains $z$ afterward.

## Depends on

- [Histories and bridges for a partially retroactive priority queue](retroactive-priority-queue-history.md)

## Proof depends on

- [Histories and bridges for a partially retroactive priority queue](retroactive-priority-queue-history.md)

## Sources

- [Demaine, Iacono and Langerman, *Retroactive data structures*](https://doi.org/10.1145/1240233.1240236), Section 5.4, Lemma 8 and Figure 4. The comparison of two suffix replays expresses the shortened-lifetime cascade.
