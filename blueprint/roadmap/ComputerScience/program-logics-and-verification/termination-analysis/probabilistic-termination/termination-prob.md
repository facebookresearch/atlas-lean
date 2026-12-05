# Termination probability

The probability `P(G) = ∑ π, P(G, π)` that rewriting from
the start symbol reaches the terminating constant `e`, where `π` ranges over words in
`{L, R}⋆` of probabilistic choices and `P(G, π)` (`pathProb`) is the product of the
probabilities along the rewriting sequence from `S` following `π` if it ends in `e`, and
`0` otherwise. The value lies in `[0, 1]` (`terminationProb_mem_Icc`) (Kobayashi, Dal Lago
and Grellois, Definition 2.2). `G` is almost surely terminating if `P(G) = 1`
(`IsAlmostSurelyTerminating`).
