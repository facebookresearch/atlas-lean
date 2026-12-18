# Document identifier gaps

Let a postings list have a finite sequence of positive integer document identifiers $d_1<\cdots<d_n$, where $n\ge 0$. Set $d_0=0$ as a reference value, not as an entry of the list. The gap sequence is $(g_1,\ldots,g_n)$, with $g_i=d_i-d_{i-1}$ for $1\le i\le n$. The empty postings list has the empty gap sequence.

## Depends on

- [Postings list](boolean-retrieval-and-inverted-indexes/postings.md)

## Proof depends on

None.

## Sources

- Justin Zobel and Alistair Moffat, "Inverted Files for Text Search Engines", ACM Computing Surveys 38(2), Article 6 (2006), doi:10.1145/1132956.1132959, p. 9 and Section 8, Compressing Inverted Lists, p. 22.
