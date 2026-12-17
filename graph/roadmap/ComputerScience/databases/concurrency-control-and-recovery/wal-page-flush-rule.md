# The write-ahead rule for page flushing

Consider a finite execution trace $(e_1,\ldots,e_m)$ in time order and its log $(r_1,\ldots,r_n)$ in append order. For each $1\le i\le m$, let $a_i$ be the number of records appended before $e_i$ and $d_i$ the length of the stable prefix just before $e_i$, with $0\le d_i\le a_i\le n$. Both counts are nondecreasing. Stability means that precisely the records with indices $1$ through $d_i$ are already on storage that survives the system crash under consideration. A page-flush event starts writing a particular volatile buffer image to its corresponding crash-surviving database page. Its input includes the image's history $H_i$, a finite list of indices in $\{1,\ldots,a_i\}$. An image starts with an empty history before any logged change; applying the page change from record $r_j$ appends $j$ to its history, and copying the image copies its history. Thus the indices relevant to a flush are the entries of $H_i$, regardless of whether their changes can still be distinguished in the page contents. The trace satisfies the write-ahead rule for page flushing if, for every page-flush event $e_i$ and every entry $j$ of $H_i$, one has $j\le d_i$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Silberschatz, H. F. Korth, and S. Sudarshan, Database System Concepts, 7th ed., Chapter 19 companion slides, slides 19.8, 19.12–19.13, and 19.30–19.33. https://www.db-book.com/slides-dir/PDF-dir/ch19.pdf
