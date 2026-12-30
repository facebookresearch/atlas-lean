# The force-log-at-commit rule

Use the finite execution trace, append-ordered log, and stable-prefix lengths $d_i$ of the page-flush rule, without assuming that the trace satisfies that rule. Extend the trace with events that declare a transaction committed, each carrying a transaction identifier $t$. An identifier names one transaction in the trace, and at most one log record is tagged as the commit record for that identifier. The trace satisfies the force-log-at-commit rule if, for every event $e_i$ declaring transaction $t$ committed, there is an index $k$ with $1\le k\le d_i$ such that $r_k$ is tagged as the commit record for $t$.

## Depends on

- [The write-ahead rule for page flushing](wal-page-flush-rule.md)

## Proof depends on

None.

## Sources

- A. Silberschatz, H. F. Korth, and S. Sudarshan, Database System Concepts, 7th ed., Chapter 19 companion slides, slides 19.12, 19.14, and 19.30–19.31. https://www.db-book.com/slides-dir/PDF-dir/ch19.pdf
