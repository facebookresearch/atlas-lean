# Pair Scan

Scan a syntactic word from left to right, replacing each occurrence of a word of `table` (the
first match in table order) by the fresh letter $\mathrm{Sum.inr}(\mathit{offset}+i)$, where `i` is
the index of that word in `table`; replacement symbols are never scanned again, and the
natural-number argument bounds the number of steps.
