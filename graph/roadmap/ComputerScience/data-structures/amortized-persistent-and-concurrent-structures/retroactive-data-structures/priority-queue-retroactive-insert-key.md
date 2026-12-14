# A retroactive key insertion adds a suffix maximum to the present queue

In an admissible [priority-queue history](retroactive-priority-queue-history.md), insert a new key $k$ at cut $i$. The modified present set is $Q_{\mathrm{now}}\cup\{z\}$, where the one new key is $z=\max(\{k\}\cup D_i)$. If no old deletion follows the cut, $z=k$.

## Proof sketch

Immediately after the inserted operation, the modified state is the old state plus the extra key $k$. Compare the two replays of the common suffix. A common insertion adds the same fresh key to both states. At a common deletion, let $a$ be the old minimum and $x$ the extra key. If $a<x$, both states delete $a$, leaving $x$ extra. If $x<a$, the modified state deletes $x$ and the old state deletes $a$, leaving $a$ extra. The two keys cannot be equal because the extra key is not in the old state. Thus the modified state remains the old state plus one extra key, and each old deletion replaces the extra key by its maximum with the old deleted key. Induction gives the formula at the end.

## Depends on

- [Histories and bridges for a partially retroactive priority queue](retroactive-priority-queue-history.md)

## Proof depends on

- [Histories and bridges for a partially retroactive priority queue](retroactive-priority-queue-history.md)

## Sources

- [Demaine, Iacono and Langerman, *Retroactive data structures*](https://doi.org/10.1145/1240233.1240236), Section 5.4, Lemma 6 and Figure 3. The paired replay gives the same cascade without explicitly storing lifetimes.
