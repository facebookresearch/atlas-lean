# Causal Triple Jump

The triple jump at step `t`: the sum over all triples `(base, left, right)` of
 `|T.evalR right - T.evalR left|` times `tripleJointProb μ ∅ base left right` along the single
 triple order `extendDecisionTreeTriple (some t) T seed univ` built from `seed`.
