# Run Backward Search

FM-index backward search over a run-length encoding `E`. For the empty pattern, return
`(0, Cslib.Algorithms.Lean.MisraGries.mass E)`. For `c :: P`, let `(sp, ep)` be the result
for `P` and let `b = countLessOf E c`. Return `(b + runRank E c sp, b + runRank E c ep)`.
