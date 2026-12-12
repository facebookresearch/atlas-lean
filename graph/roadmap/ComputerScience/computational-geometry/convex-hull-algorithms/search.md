# Search

A binary-search variant over the half-open vertex interval `[lo, hi)`.
Each round asks orientation queries and selects one midpoint half using only their answers.
Subsequent queries may depend on those answers; a singleton returns its vertex index.
