# Is Proper iff convex On expected Score subgradient

C3: a real-valued scoring rule `S` on a finite outcome type is proper if and only if its
expected score function `p ↦ expectedScore X S p p` is convex on the probability simplex and,
at every probability distribution `p`, the score vector `S p` is a subgradient of it:
`expectedScore X S p p + ∑ i, S p i * (q i - p i) ≤ expectedScore X S q q` for every
probability distribution `q`.
