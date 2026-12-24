# Wound-wait for exclusive-lock conflicts

Assign distinct timestamps from a totally ordered set to transactions, with a smaller timestamp signifying an older transaction. An exclusive lock lets its holder read or write the item and prevents any other transaction from holding a lock on it. Suppose transaction $R$ requests an exclusive lock on an item held exclusively by a distinct transaction $H$. Under wound-wait, if $R$ is older than $H$, the rule rolls back $H$ instead of making $R$ wait for $H$: the current attempt of $H$ ends, its locks are released, and its next attempt starts with the original timestamp. Otherwise, the rule leaves the request pending and rolls back neither transaction on account of this conflict.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Silberschatz, H. F. Korth and S. Sudarshan, Database System Concepts, 7th ed., Chapter 18 companion slides, slides 18.3–18.4, 18.15, 18.23 and 18.39. https://www.db-book.com/slides-dir/PDF-dir/ch18.pdf
