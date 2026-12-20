# Maximal Bias le transport Cost of feasible

Maximal bias is bounded by every feasible flow cost. Assume finite `V`, cost `d`
with `0 ≤ d x y`, genuine probability weights `S T`, and a nonnegative directed flow `h`
with outgoing minus incoming mass at least `S - T` at each vertex. Then native
`maximalBias d S T` is at most `transportCost d h`. Source: LP certificate in the proof
of Theorem 3.3, statement (9), of Dwork et al., ITCS 2012; generalizes the coupling-only
bound to all feasible flows.
