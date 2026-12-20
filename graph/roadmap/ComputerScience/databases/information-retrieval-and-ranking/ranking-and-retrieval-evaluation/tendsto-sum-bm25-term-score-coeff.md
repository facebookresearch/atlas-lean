# Binary limit with BIM coefficients

For a binary independence model `M`, a corpus
`corpus` of `N` documents (`[DecidableEq α]`), a finite query `Q`, one document `d` and fixed
real `b`, `docLen` and `avgLen`, the summed BM25 score of `d` over `Q` with the model's
coefficients `M.coeff t` (of any sign) tends, as `k` tends to `0` from above, to the retrieval
status value `M.rsv Q` of the incidence vector of `d`. No hypothesis on `M` is needed here;
a negative `M.coeff t` lies outside the nonnegative-IDF convention of `Scoring`.
This is convergence for one document, not a ranking result: ranking by that value is the
separate theorem `BinaryIndependenceModel.rankedAtLeast_posterior_eq`, not proved here.
