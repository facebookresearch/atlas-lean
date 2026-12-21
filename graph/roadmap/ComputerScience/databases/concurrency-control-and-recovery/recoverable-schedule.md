# Recoverable schedule

A finite transaction history with recorded read sources is recoverable (RC) if the following condition holds for every read: if transaction $T_j$ commits and the read by $T_j$ takes its value from a write by a distinct transaction $T_i$, then $T_i$ also commits and its commit strictly precedes the commit of $T_j$.

## Depends on

- [Finite transaction history with recorded read sources](history-with-recorded-read-sources.md)

## Proof depends on

None.

## Sources

- A. Silberschatz, H. F. Korth and S. Sudarshan, Database System Concepts, 7th-edition companion slides, Chapter 17, slides 17.28–17.29, https://www.db-book.com/slides-dir/PDF-dir/ch17.pdf
