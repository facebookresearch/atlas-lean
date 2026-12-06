# Is Proper iff convex On expected Score subgradient

X6: a regular scoring rule `S` with scores in `EReal` on a finite outcome type is proper if
and only if its self-expected score is a real function `G` on the probability simplex that is
convex there and, at every probability distribution `p`, has the score vector `S p` as a
generalized subgradient: `G p + ∑ i, S p i * (q i - p i) ≤ G q` in `EReal` for every probability
distribution `q`.
