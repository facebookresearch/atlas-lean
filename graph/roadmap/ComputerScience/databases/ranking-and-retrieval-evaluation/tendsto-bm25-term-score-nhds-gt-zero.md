# Binary limit of one term, signed coefficient

For every real coefficient `w`, every
fixed term frequency `0 < tf`, and all fixed real `b`, `docLen` and `avgLen`, the BM25 term
score tends to `w` as the saturation parameter `k` tends to `0` from above. A negative `w`
lies outside the nonnegative-IDF convention of `Scoring`; the total formula still applies.
