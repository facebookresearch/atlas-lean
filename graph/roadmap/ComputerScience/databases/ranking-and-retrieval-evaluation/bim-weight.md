# Bim Weight

The log-odds coefficient `log (p * (1 - u) / (u * (1 - p)))` of a term whose occurrence
probability is `p` in relevant and `u` in nonrelevant documents, with the natural logarithm.
It is intended for interior probabilities `0 < p < 1` and `0 < u < 1`; at other values it is
Lean's total extension of `Real.log` and division, not a log-odds ratio.
