# Wait-die permits waiting only for a younger holder

Suppose transaction $R$ requests an exclusive lock on an item held exclusively by a distinct transaction $H$. Write $\tau(T)$ for the timestamp of a transaction $T$. If wait-die leaves this request pending because of the conflict with $H$ rather than rolling back $R$, then $\tau(R)<\tau(H)$.

## Depends on

- [Wait-die for exclusive-lock conflicts](wait-die-conflict-rule.md)

## Proof depends on

None.

## Sources

- A. Silberschatz, H. F. Korth and S. Sudarshan, Database System Concepts, 7th ed., Chapter 18 companion slides, slides 18.23 and 18.39. https://www.db-book.com/slides-dir/PDF-dir/ch18.pdf
