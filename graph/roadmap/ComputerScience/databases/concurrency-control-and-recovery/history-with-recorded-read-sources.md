# Finite transaction history with recorded read sources

A finite transaction history with recorded read sources is a finite sequence of events, strictly ordered by their positions. Every event belongs to exactly one transaction and is a read of a data item, a write of a data item, a commit, or an abort. Each transaction has at most one termination event, either a commit or an abort, and that event, if present, is strictly after every read and write by that transaction. For each read, the history records either that it returns the initial value of the item or the position of the earlier write to that same item whose value it returns.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Silberschatz, H. F. Korth and S. Sudarshan, Database System Concepts, 7th-edition companion slides, Chapter 17, slides 17.11, 17.17, 17.22 and 17.29, https://www.db-book.com/slides-dir/PDF-dir/ch17.pdf
