# BIM rank equivalence, ties included

Over a finite feature universe `α`
(`[Fintype α]`), with interior probabilities `0 < M.p t < 1` and `0 < M.u t < 1` for every
term `t`, an interior prior `0 < M.prior < 1`, and nonquery neutrality `M.p t = M.u t` for
every `t ∉ Q`, ranking binary documents by posterior probability of relevance is the same
relation as ranking them by the retrieval status value `M.rsv Q`: for all `x` and `y`,
`M.posterior y ≤ M.posterior x ↔ M.rsv Q y ≤ M.rsv Q x`. This theorem does not assert
equality of scores.
