# A partially retroactive priority queue in logarithmic time

There is a [partially retroactive priority queue](retroactive-priority-queue-history.md) with distinct keys that supports admissible retroactive edits in $O(\log(m+2))$ worst-case time and present-time find-min in $O(1)$ worst-case time, where $m$ is the number of updates before the edit. The bound counts key and time comparisons and word-size arithmetic on counts at unit cost.

## Proof sketch

Keep the old history in an [augmented tree ordered by time](priority-queue-bridge-search.md) and its present live keys in a balanced tree ordered by key with their minimum cached at the root. The history tree can find the position of an update by time and the predecessor and successor cuts for an unused time by ordinary tree search. The new present set is determined before altering either tree:

- Inserting `insert(k)` adds the maximum of $k$ and the old deleted suffix maximum. Removing an old `delete-min()` adds that suffix maximum alone; its suffix starts **before** the omitted operation. A [previous bridge](priority-queue-previous-bridge-maximum.md) converts the suffix-deletion maximum into a maximum over insertion times and old nonmembership flags.
- Inserting `delete-min()` removes the minimum at the first old bridge at or after the insertion cut. Removing an old `insert(k)` removes $k$ directly if it is present; otherwise it removes the minimum at the first old bridge at or after the cut **after** that operation. At a bridge, the [live set is the old present keys inserted by that cut](priority-queue-bridges-are-zero-prefixes.md). Thus the minimum is over an insertion-time prefix with old membership flags.

Among insertion records that remain in the history, at most one changes its present-membership flag. A newly inserted record is initialized with its new flag; a removed insertion record simply disappears. Update the present tree, add or remove the history record, and change the flag at the affected surviving insertion time if necessary. All reads and writes use only a constant number of logarithmic-time tree operations. The present tree supports constant-time find-min, with an absent answer for an empty tree. No schedule of the lifetimes of deleted keys is maintained.

## Depends on

- [Histories and bridges for a partially retroactive priority queue](retroactive-priority-queue-history.md)

## Proof depends on

- [Bridges are zero prefixes of the signed priority-queue history](priority-queue-bridges-are-zero-prefixes.md)
- [A previous bridge identifies the maximum key deleted after a cut](priority-queue-previous-bridge-maximum.md)
- [A retroactive key insertion adds a suffix maximum to the present queue](priority-queue-retroactive-insert-key.md)
- [Removing a past delete-min adds the old suffix maximum](priority-queue-remove-past-delete-min.md)
- [An inserted delete-min removes the minimum at the next bridge](priority-queue-retroactive-insert-delete-min.md)
- [Removing a past key insertion loses one present key](priority-queue-remove-past-insert-key.md)
- [Augmented search trees find bridge cuts and key extrema](priority-queue-bridge-search.md)

## Sources

- [E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures", *ACM Transactions on Algorithms* 3(2), Article 13, 2007](https://doi.org/10.1145/1240233.1240236): Section 5.4: the definitions of $Q_t$, $I_{\ge t}$, $D_{\ge t}$ and bridges, Lemma 6, Corollary 1, Lemma 7, Lemma 8, Corollary 2 and Theorem 9 with its proof (weights $0, +1, -1$, bridges as zero prefix sums)
- [E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures", *ACM Transactions on Algorithms* 3(2), Article 13, 2007, authors' copy — readable copy](https://erikdemaine.org/papers/Retroactive_TALG/paper.pdf)
