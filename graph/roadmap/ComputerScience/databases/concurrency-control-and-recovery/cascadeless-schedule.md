# Cascadeless schedule

A finite transaction history with recorded read sources is cascadeless (ACA) if, whenever a read by transaction $T_j$ takes its value from a write by a distinct transaction $T_i$, $T_i$ commits and its commit strictly precedes that read, whether or not $T_j$ commits.

## Depends on

- [Finite transaction history with recorded read sources](history-with-recorded-read-sources.md)

## Proof depends on

None.

## Sources

- A. Silberschatz, H. F. Korth and S. Sudarshan, Database System Concepts, 7th-edition companion slides, Chapter 17, slide 17.30, https://www.db-book.com/slides-dir/PDF-dir/ch17.pdf
