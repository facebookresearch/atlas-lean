# Binary limit of a query score

For a corpus `corpus` of `N` documents (multisets of
terms, `[DecidableEq α]`), a finite query `Q`, real coefficients `w t` of any sign, a document
`d` and fixed real `b`, `docLen` and `avgLen`, the summed BM25 score of `d` over `Q` with term
frequencies `corpus.tf t d` tends, as `k` tends to `0` from above, to the sum of `w t` over the
query terms with positive frequency in `d`. Negative `w t` lie outside the nonnegative-IDF
convention of `Scoring`; the total formula still applies.
