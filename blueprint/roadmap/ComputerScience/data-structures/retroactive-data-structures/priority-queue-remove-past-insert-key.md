# Removing a past key insertion loses one present key

Remove the insertion of key $k$ at position $j$ in an old [priority-queue history](retroactive-priority-queue-history.md), and assume the resulting history is admissible. The modified present set is $Q_{\mathrm{now}}\setminus\{z\}$. If $k\in Q_{\mathrm{now}}$, then $z=k$. Otherwise let $r$ be the first old bridge at or after cut $j$, **after** the omitted insertion in the old history; then $z=\min Q_r$.

## Proof sketch

Immediately after the place of the omitted insertion, the modified queue lacks $k$ relative to the old state $Q_j$. All later operations are the same. The [missing-key cascade](priority-queue-missing-key-cascade.md) therefore either leaves $k$ missing if it survives in the old history or identifies $z$ at the first bridge reached by the cascade. If $k$ does not survive, cut $j$ is not a bridge because $k$ is live immediately after its insertion. A bridge just before the omitted insertion does not determine the answer.

## Depends on

- [Histories and bridges for a partially retroactive priority queue](retroactive-priority-queue-history.md)

## Proof depends on

- [A missing key propagates to the first bridge it reaches](priority-queue-missing-key-cascade.md)

## Sources

- [Demaine, Iacono and Langerman, *Retroactive data structures*](https://doi.org/10.1145/1240233.1240236), Section 5.4, Corollary 2.
