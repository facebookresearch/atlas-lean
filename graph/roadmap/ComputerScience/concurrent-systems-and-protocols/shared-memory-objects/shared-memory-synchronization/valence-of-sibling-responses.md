# Valence of responses to one pending operation

In the full computation tree $T$ of a two-process wait-free binary consensus protocol and its pruning $T'$, fix a retained node and one process $p$. Suppose every retained $p$-child is univalent in $T'$.

If one retained $p$-child is $1$-valent in $T'$, every $p$-child in $T$ survives and is $1$-valent in $T'$. In particular, when the pending operation has two possible responses, both survive in this case. If no retained $p$-child is $1$-valent, every retained $p$-child is $0$-valent in $T'$.

## Depends on

- [Process choices after pruning 1-valent responses](pruning-one-valent-responses.md)
- [Univalence in a 1-full computation tree](univalence-in-a-one-full-computation-tree.md)

## Proof depends on

- [Full subtrees after pruning 1-valent responses](one-fullness-after-pruning.md)

## Expansion

Transfer the witness child's valence to $T$ and check what a sibling of any other full-tree valence would do to its survival. Keep the conclusion for $0$ asymmetric, since an omitted response need not be $0$-valent.

## Sources

The sibling criterion is derived here from the full-tree test and preservation of 1-valence.
