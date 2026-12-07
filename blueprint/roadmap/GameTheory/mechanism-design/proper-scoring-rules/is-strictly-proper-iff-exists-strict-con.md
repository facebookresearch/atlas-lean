# Is Strictly Proper iff exists strict Convex On subgradient

C2: a real-valued scoring rule `S` on a finite outcome type is strictly proper if and only
if there are a function `G`, strictly convex on the probability simplex, and a subgradient
selection `G'` of `G` on the simplex, `G p + ∑ i, G' p i * (q i - p i) ≤ G q` for all
probability distributions `p` and `q`, such that `S p i = G p - ∑ j, G' p j * p j + G' p i`
for every probability distribution `p` and outcome `i`.
