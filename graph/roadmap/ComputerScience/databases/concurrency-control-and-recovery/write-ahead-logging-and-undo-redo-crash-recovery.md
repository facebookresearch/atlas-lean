# Write-ahead logging and undo/redo crash recovery

This node collects the model and correctness statement of write-ahead-logging recovery.

## Expansion

1. **Model.** Combine volatile buffer pages, stable database page images carrying page sequence numbers, and a stable log into one recovery state. Specify ordinary update records with before and after images, and integrate commit records and compensation records with optional undo-next links.
2. **Assumptions.** Impose the page-flush write-ahead and force-log-at-commit rules on the integrated model. State the isolation premise that another transaction cannot overwrite an item written by a transaction that has not yet committed or completed its abort, and justify it under strict two-phase locking.
3. **Recovery correctness.** Specify the complete restart procedure. Identify the transactions with neither a durable commit nor a completed rollback. Scan forward in log order to replay missing page changes, including changes by incomplete transactions and actions recorded by compensation records, using page sequence numbers to skip changes already reflected in a page. Then undo the remaining updates of incomplete transactions in reverse log order, appending compensation records. Prove that the resulting state reflects exactly the committed transactions.
4. **Repeated crashes.** Prove correctness across crashes during restart by connecting single-record redo idempotence to the page image that actually survives a crash; redo may have to run again if its result did not survive. Show that durable compensation records are replayed and that undo follows their undo-next links rather than undoing an already compensated update, with an absent link ending that transaction's backward traversal. Give the counterexample without isolation in which restoring an earlier incomplete transaction's before image erases a later committed write to the same item.

## Depends on


- [Operation of a schedule](../conflict-serializability/op.md)
- [The write-ahead rule for page flushing](wal-page-flush-rule.md)
- [The force-log-at-commit rule](force-log-at-commit.md)
- [Compensation log records and their undo-next field](compensation-log-record.md)

## Proof depends on

- [Page-sequence-number-guarded redo is idempotent](page-lsn-redo-idempotence.md)

## Sources

- ARIES: A Transaction Recovery Method Supporting Fine-Granularity Locking and Partial Rollbacks Using Write-Ahead Logging (Mohan et al.), TODS 1992 — ACM TODS 17(1) 1992, abstract (p. 94): write-ahead logging, repeating history, a log sequence number in each page, logged rollbacks chained to forward records with bounded logging under repeated failures during restart. <https://cs.uwaterloo.ca/~david/cs448/aries-mohan.pdf>
- A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition, Chapter 19 slides 19.16 (no transaction modifies an item modified by an uncommitted one, ensured by strict two-phase locking), 19.19 (repeating history), 19.27–19.28 (redo and undo phases), 19.31 (commit after the commit record is stable; the write-ahead rule), 19.62 (page sequence numbers prevent repeated redo) and 19.63 (compensation records with an undo-next field). <https://www.db-book.com/slides-dir/PDF-dir/ch19.pdf>
