# Is Strictly Proper iff exists strict Convex On subgradient

X5: a regular scoring rule `S` with scores in `EReal` on a finite outcome type is strictly
proper if and only if there are a real function `G`, strictly convex on the probability simplex,
and a generalized subgradient selection `G'` of `G` on the simplex, with `G' p i ≠ ⊤` and
`G' p i = ⊥` only if `p i = 0`, and `G p + ∑ i, G' p i * (q i - p i) ≤ G q` in `EReal` for all
probability distributions `p` and `q`, such that `S p i = G p - ∑ j, G' p j * p j + G' p i` for
every probability distribution `p` and outcome `i`.
