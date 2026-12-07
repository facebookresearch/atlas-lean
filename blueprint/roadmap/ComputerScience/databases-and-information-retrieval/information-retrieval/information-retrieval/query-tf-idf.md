# Query Tf Idf

The tf-idf vector of a query `q`, given as a multiset of terms: weight
`count(t, q) * idf(t)`. A query term in no document gets weight `0` (`idf` is `0` there).
Needs `[DecidableEq α]`.
