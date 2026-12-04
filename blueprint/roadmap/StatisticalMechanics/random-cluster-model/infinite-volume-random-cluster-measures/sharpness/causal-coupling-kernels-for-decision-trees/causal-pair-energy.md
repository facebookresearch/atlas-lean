# Causal Pair Energy

The pair energy at step `t`: the sum over all pairs `(base, target)` of
 `(T.evalR base - T.evalR target) ^ 2` times `jointProb μ ∅ base target` along the causal order
 `extendDecisionTreeAt t T base univ`.
